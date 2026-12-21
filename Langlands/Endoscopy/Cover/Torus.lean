import Langlands.Endoscopy.LocalDuality.FundamentalClasses
import Langlands.Endoscopy.Cover.DualPullback
import Langlands.Endoscopy.Cover.FinitePushout
import Langlands.Endoscopy.Cover.LGroup
import Langlands.GroupScheme.AffinePointFiniteCoordinates
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Mathlib.Topology.Algebra.Group.Units

/-! # The pseudo-universal cover and finite covers of a torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality

universe u v w

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)

/-- The ordinary continuous Weil one-cocycles of the analytic dual. -/
def ordinaryCocycles : Subgroup C(W, AnalyticDual ρ) where
  carrier := {c | ∀ w v, c (w * v) = c w * (q w • c v)}
  one_mem' := by intro w v; exact (mul_one _).symm
  mul_mem' := by
    intro c e hc he w v
    change c (w * v) * e (w * v) = c w * e w * (q w • (c v * e v))
    rw [hc, he, smul_mul']
    ac_rfl
  inv_mem' := by
    intro c hc w v
    change (c (w * v))⁻¹ = (c w)⁻¹ * (q w • (c v)⁻¹)
    rw [hc, mul_inv, smul_inv']

/-- Boundedness in the complex torus means containment in a compact subset. -/
def IsBoundedCochain {ρ : Representation ℤ Γ M} (c : C(W, AnalyticDual ρ)) : Prop :=
  ∃ U : Set (AnalyticDual ρ), IsCompact U ∧ ∀ w, c w ∈ U

/-- A bounded cochain together with its negative differential on the Galois group. -/
def boundedPairs : Subgroup (TwoCocycle ρ × C(W, AnalyticDual ρ)) where
  carrier := {x | IsBoundedCochain x.2 ∧ ∀ w v,
    x.2 (w * v) = x.2 w * (q w • x.2 v) * lCocycle x.1 (q w, q v)}
  one_mem' := by
    refine ⟨⟨{1}, isCompact_singleton, fun _ => rfl⟩, ?_⟩
    intro w v
    change (1 : AnalyticDual ρ) = 1 * 1 * 1
    simp
  mul_mem' := by
    rintro ⟨t,c⟩ ⟨s,e⟩ ⟨⟨U,hU,hu⟩,hc⟩ ⟨⟨V,hV,hv⟩,he⟩
    refine ⟨⟨(fun p : AnalyticDual ρ × AnalyticDual ρ => p.1 * p.2) '' (U ×ˢ V),
      (hU.prod hV).image continuous_mul, fun w => ⟨(c w,e w), ⟨hu w,hv w⟩, rfl⟩⟩, ?_⟩
    intro w v
    change c (w * v) * e (w * v) = c w * e w * (q w • (c v * e v)) *
      (lCocycle t (q w,q v) * lCocycle s (q w,q v))
    dsimp only at hc he
    rw [hc, he, smul_mul']
    ac_rfl
  inv_mem' := by
    rintro ⟨t,c⟩ ⟨⟨U,hU,hu⟩,hc⟩
    refine ⟨⟨Inv.inv '' U, hU.image continuous_inv, fun w => ⟨c w, hu w, rfl⟩⟩, ?_⟩
    intro w v
    change (c (w * v))⁻¹ = (c w)⁻¹ * (q w • (c v)⁻¹) * (lCocycle t (q w,q v))⁻¹
    dsimp only at hc
    rw [hc, mul_inv, mul_inv, smul_inv']

/-- Discrete ambient group for the evaluation pullback. -/
def BoundedPairs := ↥(boundedPairs ρ q)

instance : CommGroup (BoundedPairs ρ q) := inferInstanceAs (CommGroup (boundedPairs ρ q))
instance : TopologicalSpace (BoundedPairs ρ q) := ⊥
instance : DiscreteTopology (BoundedPairs ρ q) := ⟨rfl⟩

/-- Forget the discrete topology. -/
def BoundedPairs.rep : BoundedPairs ρ q ≃* boundedPairs ρ q := MulEquiv.refl _

/-- The sign is the one in (2.2.1). -/
def negativeDifferential : BoundedPairs ρ q →* TwoCocycle ρ :=
  (MonoidHom.fst _ _).comp ((boundedPairs ρ q).subtype.comp (BoundedPairs.rep ρ q).toMonoidHom)

/-- The ordinary cocycle underlying a pair in the kernel. -/
def kernelCocycle : (negativeDifferential ρ q).ker →* ordinaryCocycles ρ q where
  toFun k := ⟨(BoundedPairs.rep ρ q k.val).val.2, by
    intro w v
    have h := (BoundedPairs.rep ρ q k.val).property.2 w v
    have hk : (BoundedPairs.rep ρ q k.val).val.1 = 1 := k.property
    rw [hk] at h
    exact h.trans (mul_one _)⟩
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The bounded form of Langlands' cochain lifting lemma (Kaletha, Lemma 2.2.1). -/
def BoundedCochainLifting : Prop := Function.Surjective (negativeDifferential ρ q)

variable {S : Type w} [CommGroup S] [TopologicalSpace S]
  (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ))

/-- Ordinary torus correspondence on representatives, including the unitary condition. -/
def IsOrdinaryTorusLLC : Prop :=
  Function.Surjective L ∧
  (∀ z z', L z = L z' ↔ ∃ a : AnalyticDual ρ, ∀ w,
    z'.val w = a * z.val w * (q w • a⁻¹)) ∧
  ∀ z, IsBoundedCochain z.val ↔ ∀ s, ‖(L z s : ℂ)‖ = 1

/-- Evaluation data on the kernel of the negative differential. -/
def unitaryCorrespondence (hL : IsOrdinaryTorusLLC ρ q L) :
    (negativeDifferential ρ q).ker →* (S →ₜ* Circle) where
  toFun k :=
    let φ := L (kernelCocycle ρ q k)
    ⟨Langlands.Group.UnitaryCharacterExtension.toCircle φ.toMonoidHom
      ((hL.2.2 _).mp (BoundedPairs.rep ρ q k.val).property.1),
      (Units.continuous_val.comp φ.continuous).subtype_mk _⟩
  map_one' := by
    apply DFunLike.ext
    intro s
    apply Circle.ext
    change ((L (kernelCocycle ρ q 1) s : ℂˣ) : ℂ) = 1
    rw [map_one, map_one]
    rfl
  map_mul' := by
    intro a b
    apply DFunLike.ext
    intro s
    apply Circle.ext
    change (L (kernelCocycle ρ q (a * b)) s : ℂ) =
      (L (kernelCocycle ρ q a) s : ℂ) * (L (kernelCocycle ρ q b) s : ℂ)
    rw [map_mul, map_mul]
    rfl

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)

/-- The actual affine points with their regular-function topology. -/
def TorusPoints := GroupScheme.affinePoints T.toGrp (CommAlgCat.of F F)

instance : CommGroup (TorusPoints F T) := _root_.CategoryTheory.Hom.commGroup

instance : TopologicalSpace (TorusPoints F T) := by
  letI : TopologicalSpace (CommAlgCat.of F F) := inferInstanceAs (TopologicalSpace F)
  exact GroupScheme.affinePointsTopologicalSpace T.toGrp (CommAlgCat.of F F)

/-- The canonical comparison of the torus kernel with Definition 2.1.1. -/
def torusKernelMap : PontryaginDual (TwoCocycle (torusAction F K T)) →ₜ*
    PseudoFundamental F K T.toGrp hT.isConnectedReductive_of_fieldSplitting :=
  PontryaginDual.map (cocyclePull _ _ (torusToFundamental F K T hT).toLinearMap
    (torusToFundamental F K T hT).isIntertwining)

/-- A character of the pseudo-fundamental group corresponds to a cocycle by evaluation. -/
def Represents {n : ℕ} (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)
    (t : TwoCocycle ρ) : Prop := ∀ κ, (x κ : ℂˣ) = Circle.toUnits (κ t)

variable (hL : IsOrdinaryTorusLLC ρ q L) (hd : BoundedCochainLifting ρ q)

/-- The pseudo-universal cover as a group of points with compatible evaluations. -/
abbrev UniversalTorusCover :=
  ↥(dualPullback (negativeDifferential ρ q) (unitaryCorrespondence ρ q L hL))

/-- The extension in (2.1.1) obtained by dualizing (2.2.1). -/
abbrev universalTorusExtension :
    GroupExtension (PontryaginDual (TwoCocycle ρ)) (UniversalTorusCover ρ q L hL) S :=
  dualPullbackExtension (negativeDifferential ρ q) (unitaryCorrespondence ρ q L hL) hd

/-- The torus extension is abelian. -/
theorem universalTorusCentral (hd : BoundedCochainLifting ρ q) :
    (universalTorusExtension ρ q L hL hd).inl.range ≤ Subgroup.center _ :=
  by rw [Subgroup.center_eq_top]; exact le_top

variable {m : ℕ} (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity m ℂ)

/-- The finite cover of the torus associated to `x`. -/
abbrev torusExtension := finiteExtension (universalTorusExtension ρ q L hL hd)
  (universalTorusCentral ρ q L hL hd) x

/-- Negative differential fiber description with the graph of the correspondence.
For any bounded representative `b` over `t`, evaluation at `b` is multiplied
by the ordinary character of the quotient cochain `c / b`. -/
def TorusCorrespondenceAt (t : TwoCocycle ρ) : Prop :=
  let D := universalTorusExtension ρ q L hL hd
  let u := toFinitePushout D (universalTorusCentral ρ q L hL hd) x
  let R := torusExtension ρ q L hL hd x
  ∃ e : CochainClasses t q ≃ GenuineCharacter R.inl,
    (∀ (c : ParameterCochain t q) (b : BoundedPairs ρ q), negativeDifferential ρ q b = t →
      ∃ z : ordinaryCocycles ρ q,
        (∀ w, c.val w = (BoundedPairs.rep ρ q b).val.2 w * z.val w) ∧
        ∀ p, (e (Quot.mk _ c)).val (u p) = Circle.toUnits (p.val.2 b) * L z (D.rightHom p)) ∧
    ∃ E : GenuineCharacter R.inl ≃ ParameterClasses t q,
      ∀ c : ParameterCochain t q, ∃ φ : ParameterLift t q,
        (∀ w, (φ.val w).left = c.val w) ∧ E (e (Quot.mk _ c)) = Quot.mk _ φ

/-- Topology and character correspondence for each finite pushout. -/
def TorusCoverAt : Prop :=
  let D := universalTorusExtension ρ q L hL hd
  IsTopologicalGroup (UniversalTorusCover ρ q L hL) ∧
  T2Space (UniversalTorusCover ρ q L hL) ∧ LocallyCompactSpace (UniversalTorusCover ρ q L hL) ∧
  TopologicalGroup.IsSES D.inl D.rightHom ∧
  ∀ (n : ℕ) [NeZero n] (y : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ),
    let R := torusExtension ρ q L hL hd y
    TopologicalGroup.IsSES R.inl R.rightHom ∧ IsCoveringMap R.rightHom ∧
    (∃! t, Represents ρ y t) ∧
    ∀ t, Represents ρ y t → t ^ n = 1 ∧ TorusCorrespondenceAt ρ q L hL hd y t

/-- Kaletha (2.1.1) for tori and Corollary 2.2.4(3)–(4), with the two classical
inputs on ordinary torus cocycles and cochain lifting explicit. -/
def TorusCoverStatement : Prop :=
  ∀ (k E : Type u) [Field k] [Field E] [Algebra k E] [IsSepClosure k E]
    [TopologicalSpace k] [IsTopologicalRing k] [T2Space k] [LocallyCompactSpace k]
    (U : CommGroupScheme (Spec (CommRingCat.of k))) (hU : IsTorus U.toGrp),
    Function.Bijective (torusKernelMap k E U hU) ∧
    ∀ (V : Type v) [Group V] [TopologicalSpace V] [IsTopologicalGroup V]
      (π : V →ₜ* (E ≃ₐ[k] E))
      (ℒ : ordinaryCocycles (torusAction k E U) π →* (TorusPoints k U →ₜ* ℂˣ))
      (hℒ : IsOrdinaryTorusLLC (torusAction k E U) π ℒ)
      (hπ : BoundedCochainLifting (torusAction k E U) π),
      TorusCoverAt (torusAction k E U) π ℒ hℒ hπ

end Langlands.Endoscopy.Cover
