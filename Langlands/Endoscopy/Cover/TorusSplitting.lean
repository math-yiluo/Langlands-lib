import Langlands.Endoscopy.Cover.HyperCocycle
import Langlands.Endoscopy.Cover.Torus
import Langlands.GroupTheory.ExtensionPullback

/-! # Splitting the torus cover over the simply connected torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open GroupTheory

universe u v w r s

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
  {Y : Type w} [CommGroup Y] (a : Y →* HyperCocycle f)

/-- Restriction of characters to the cocharacters of the simply connected torus. -/
def analyticPull : AnalyticDual ρ →ₜ* AnalyticDual τ where
  toFun x := (AnalyticDual.character τ).symm
    ((AnalyticDual.character ρ x).comp f.toLinearMap.toAddMonoidHom.toMultiplicative)
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    apply (continuous_induced_rng (f := AnalyticDual.coordinates τ)).mpr
    exact continuous_pi fun n => (continuous_apply (f n)).comp
      (show Continuous (AnalyticDual.coordinates ρ) from continuous_induced_dom)

omit [TopologicalSpace Γ] in
/-- The intertwining equation transfers to contragredient characters. -/
theorem analyticPull_smul (δ : Γ) (x : AnalyticDual ρ) :
    analyticPull f (δ • x) = δ • analyticPull f x := by
  apply (AnalyticDual.character τ).injective
  apply MonoidHom.ext
  intro n
  change (AnalyticDual.character ρ x) (.ofAdd (ρ δ⁻¹ (f n.toAdd))) =
    (AnalyticDual.character ρ x) (.ofAdd (f (τ δ⁻¹ n.toAdd)))
  rw [f.isIntertwining]

/-- The first coordinate of a family of hypercocycles. -/
abbrev familyCocycle := (HyperCocycle.fst f).toMonoidHom.comp a

/-- A bounded Weil cochain with prescribed negative differential and an index
specifying the Galois hypercocycle. -/
abbrev FamilyPairs := Pullback (negativeDifferential ρ q) (familyCocycle f a)

/-- The differential with values in the indexing group. -/
abbrev familyIndex : FamilyPairs f q a →* Y := pullbackSnd _ _

/-- The ordinary kernel after forgetting the index. -/
def forgetIndex : (familyIndex f q a).ker →* (negativeDifferential ρ q).ker :=
  ((pullbackFst _ _).comp (familyIndex f q a).ker.subtype).codRestrict _ (by
    intro k
    change negativeDifferential ρ q k.val.val.1 = 1
    have he : negativeDifferential ρ q k.val.val.1 = familyCocycle f a k.val.val.2 :=
      k.val.property
    rw [he, show k.val.val.2 = 1 from k.property, map_one])

/-- Every index has a lift by bounded cochain lifting. -/
theorem family_surjective (hd : BoundedCochainLifting ρ q) :
    Function.Surjective (familyIndex f q a) := by
  intro y
  obtain ⟨b,hb⟩ := hd (familyCocycle f a y)
  exact ⟨⟨(b,y),hb⟩,rfl⟩

/-- The Galois cochain in the analytic topology. -/
def analyticCorrection (p : HyperCocycle f) : C(Γ, AnalyticDual τ) :=
  ⟨fun δ => (AnalyticDual.character τ).symm (HyperCocycle.snd f p δ),
    ((HyperCocycle.isPair f p).1.comp (AnalyticDual.character τ).symm).continuous⟩

/-- The formula `c̄₁ · c₂` of Construction 2.3.1 on cocycle representatives. -/
def correctedCocycle : FamilyPairs f q a →* ordinaryCocycles τ q where
  toFun x :=
    let b := (BoundedPairs.rep ρ q x.val.1).val.2
    let p := a x.val.2
    ⟨⟨fun w => analyticPull f (b w) * analyticCorrection f p (q w),
      ((analyticPull f).continuous.comp b.continuous).mul
        ((analyticCorrection f p).continuous.comp q.continuous)⟩, by
      intro w v
      have hb : b (w * v) = b w * (q w • b v) * lCocycle (HyperCocycle.fst f p) (q w,q v) := by
        have he := (BoundedPairs.rep ρ q x.val.1).property.2 w v
        have hx : (BoundedPairs.rep ρ q x.val.1).val.1 = HyperCocycle.fst f p := x.property
        rw [hx] at he
        exact he
      have hc : analyticCorrection f p (q w) * (q w • analyticCorrection f p (q v)) =
          analyticCorrection f p (q w * q v) *
            analyticPull f (lCocycle (HyperCocycle.fst f p) (q w,q v)) :=
        (HyperCocycle.isPair f p).2 _ _
      change analyticPull f (b (w * v)) * analyticCorrection f p (q (w * v)) =
        analyticPull f (b w) * analyticCorrection f p (q w) *
        (q w • (analyticPull f (b v) * analyticCorrection f p (q v)))
      rw [hb, map_mul, map_mul, analyticPull_smul, map_mul, smul_mul', mul_mul_mul_comm
        (analyticPull f (b w)) (analyticCorrection f p (q w)), hc]
      ac_rfl⟩
  map_one' := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    change (1 : AnalyticDual τ) * analyticCorrection f (a 1) (q w) = 1
    rw [map_one a]
    exact one_mul (1 : AnalyticDual τ)
  map_mul' x y := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro w
    change _ * analyticCorrection f (a (x.val.2 * y.val.2)) (q w) = _
    rw [map_mul a]
    exact mul_mul_mul_comm (analyticPull f ((BoundedPairs.rep ρ q x.val.1).val.2 w))
      (analyticPull f ((BoundedPairs.rep ρ q y.val.1).val.2 w))
      (analyticCorrection f (a x.val.2) (q w)) (analyticCorrection f (a y.val.2) (q w))

variable {T : Type r} [CommGroup T] [TopologicalSpace T]
  {U : Type s} [CommGroup U] [TopologicalSpace U]
  (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)) (J : ordinaryCocycles τ q →* (U →ₜ* ℂˣ))
  (d : U →ₜ* T)

/-- Ordinary torus Langlands functoriality for a single torus map. -/
def IsNaturalTorusLLC : Prop :=
  ∀ (z : ordinaryCocycles ρ q) (z' : ordinaryCocycles τ q),
    (∀ w, z'.val w = analyticPull f (z.val w)) → ∀ u, J z' u = L z (d u)

variable [TopologicalSpace Y] [DiscreteTopology Y] (hL : IsOrdinaryTorusLLC ρ q L)
  (hd : BoundedCochainLifting ρ q)

/-- The unitary correspondence on the kernel of the indexed differential. -/
abbrev familyLLC := (unitaryCorrespondence ρ q L hL).comp (forgetIndex f q a)

/-- The torus cover formed with the indicated family of hypercocycles. -/
abbrev FamilyCover := ↥(dualPullback (familyIndex f q a) (familyLLC f q a L hL))

/-- The torus extension with kernel dual to the indexing group. -/
abbrev familyExtension := dualPullbackExtension (familyIndex f q a) (familyLLC f q a L hL)
  (family_surjective f q a hd)

/-- The splitting is prescribed on the base and on each cochain evaluation. -/
def IsTorusSplitting (σ : U →* FamilyCover f q a L hL) : Prop :=
  Continuous σ ∧ (familyExtension f q a L hL hd).rightHom.comp σ = d.toMonoidHom ∧
  ∀ u x, Circle.toUnits ((σ u).val.2 x) = J (correctedCocycle f q a x) u

/-- Construction 2.3.1 for any family of hypercocycles, including all pairs
and the subfamily of central cocycles. -/
def TorusSplittingStatement : Prop :=
  ∀ {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    [AddCommGroup M] [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap τ ρ)
    {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
    {Y : Type w} [CommGroup Y] [TopologicalSpace Y] [DiscreteTopology Y]
    (a : Y →* HyperCocycle f)
    {T : Type r} [CommGroup T] [TopologicalSpace T]
    [IsTopologicalGroup T] [T2Space T] [LocallyCompactSpace T]
    {U : Type s} [CommGroup U] [TopologicalSpace U]
    (L : ordinaryCocycles ρ q →* (T →ₜ* ℂˣ)) (J : ordinaryCocycles τ q →* (U →ₜ* ℂˣ))
    (d : U →ₜ* T) (hL : IsOrdinaryTorusLLC ρ q L) (hd : BoundedCochainLifting ρ q),
    IsOrdinaryTorusLLC τ q J → IsNaturalTorusLLC f q L J d →
    let D := familyExtension f q a L hL hd
    LocallyCompactSpace (FamilyCover f q a L hL) ∧ TopologicalGroup.IsSES D.inl D.rightHom ∧
    (∀ x, IsBoundedCochain (correctedCocycle f q a x).val) ∧
    ∃! σ, IsTorusSplitting f q a L J d hL hd σ

end Langlands.Endoscopy.Cover
