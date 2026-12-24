import Langlands.Endoscopy.Cover.Torus
import Langlands.Endoscopy.Cover.DualPullbackProof
import Langlands.Endoscopy.Cover.FinitePushoutProof
import Langlands.Endoscopy.Cover.LGroupProof
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.HarmonicAnalysis.CompactCharacterCompleteness
import Mathlib.Algebra.Module.CharacterModule
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Duality and genuine characters of the covers of a torus -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality

universe u v w

private theorem dualPull_bijective {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ]
    [AddCommGroup M] [AddCommGroup N] {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : Representation.IntertwiningMap ρ τ) (hf : Function.Bijective f) :
    Function.Bijective (PontryaginDual.map (cocyclePull ρ τ f.toLinearMap f.isIntertwining)) := by
  let e := f.ofBijective hf
  let g := e.symm.toIntertwiningMap
  let p := cocyclePull ρ τ f.toLinearMap f.isIntertwining
  let r := cocyclePull τ ρ g.toLinearMap g.isIntertwining
  have h : Function.LeftInverse (PontryaginDual.map r) (PontryaginDual.map p) := by
    intro χ
    apply PontryaginDual.ext
    intro t
    change χ (p (r t)) = χ t
    apply congrArg χ
    apply (TwoCocycle.rep ρ).injective
    apply Subtype.ext
    refine funext fun a => MonoidHom.ext fun m => ?_
    change TwoCocycle.eval ρ t a (.ofAdd (e.symm (e m.toAdd))) = TwoCocycle.eval ρ t a m
    rw [e.symm_apply_apply]; rfl
  have k : Function.LeftInverse (PontryaginDual.map p) (PontryaginDual.map r) := by
    intro χ
    apply PontryaginDual.ext
    intro t
    change χ (r (p t)) = χ t
    apply congrArg χ
    apply (TwoCocycle.rep τ).injective
    apply Subtype.ext
    refine funext fun a => MonoidHom.ext fun m => ?_
    change TwoCocycle.eval τ t a (.ofAdd (e (e.symm m.toAdd))) = TwoCocycle.eval τ t a m
    rw [e.apply_symm_apply]; rfl
  exact ⟨h.injective, k.surjective⟩

section Bidual

variable (Z : Type u) [CommGroup Z] [TopologicalSpace Z] [DiscreteTopology Z]

/-- Evaluation into the Pontryagin bidual of a discrete abelian group. -/
def evalDual : Z →* PontryaginDual (PontryaginDual Z) where
  toFun z :=
    { toFun := fun χ => χ z
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := by
        change Continuous (fun χ : Z →ₜ* Circle => χ z)
        exact continuous_eval_const z }
  map_one' := PontryaginDual.ext fun χ => map_one χ
  map_mul' z y := PontryaginDual.ext fun χ => map_mul χ z y

private def rationalCircleMap : AddCircle (1 : ℚ) →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.map (AddSubgroup.zmultiples (1 : ℚ))
    (AddSubgroup.zmultiples (1 : ℝ)) (Rat.castHom ℝ).toAddMonoidHom (by
      rintro x ⟨n, rfl⟩
      exact ⟨n, by simp⟩)

private theorem rationalCircleMap_injective : Function.Injective rationalCircleMap := by
  apply (injective_iff_map_eq_zero _).2
  intro a ha
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk'_surjective (AddSubgroup.zmultiples (1 : ℚ)) a
  change ((q : ℝ) : AddCircle (1 : ℝ)) = 0 at ha
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).1 ha
  apply (AddCircle.coe_eq_zero_iff _).2
  refine ⟨n, ?_⟩
  simp only [zsmul_one] at hn ⊢
  exact_mod_cast hn

/-- Each continuous circle character of the compact dual is evaluation at a unique point. -/
theorem evalDual_bijective : Function.Bijective (evalDual Z) := by
  constructor
  · apply (injective_iff_map_eq_one _).2
    intro z hz
    by_contra h
    have ha : Additive.ofMul z ≠ (0 : Additive Z) := h
    obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero ha
    let φ : PontryaginDual Z :=
      { toFun := fun x => AddCircle.toCircle (rationalCircleMap (c (Additive.ofMul x)))
        map_one' := by simp
        map_mul' := by
          intro x y
          change AddCircle.toCircle (rationalCircleMap (c (Additive.ofMul x + Additive.ofMul y))) = _
          simp only [map_add, AddCircle.toCircle_add]
        continuous_toFun := continuous_of_discreteTopology }
    have he : AddCircle.toCircle (rationalCircleMap (c (Additive.ofMul z))) = 1 :=
      DFunLike.congr_fun hz φ
    apply hc
    apply rationalCircleMap_injective
    apply AddCircle.injective_toCircle one_ne_zero
    simpa only [map_zero, AddCircle.toCircle_zero] using he
  · apply MonoidHom.range_eq_top.mp
    apply HarmonicAnalysis.CompactCharacterCompleteness.eq_top_of_separates
    intro χ ψ h
    by_contra! hn
    exact h (PontryaginDual.ext fun z => hn ⟨evalDual Z z, z, rfl⟩)

end Bidual

variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
  {n : ℕ} [NeZero n] (x : PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity n ℂ)

/-- A finite character on the dual of the discrete cocycles determines a unique cocycle. -/
theorem represents_unique : ∃! t, Represents ρ x t := by
  let χ : PontryaginDual (PontryaginDual (TwoCocycle ρ)) :=
    ⟨(rootsOfUnitytoCircle n).comp x.toMonoidHom,
      ((Units.continuous_val.comp continuous_subtype_val).comp x.continuous).subtype_mk _⟩
  obtain ⟨t, ht⟩ := (evalDual_bijective _).2 χ
  refine ⟨t, fun κ => Units.ext (congrArg Subtype.val (DFunLike.congr_fun ht κ).symm), ?_⟩
  intro s hs
  apply (evalDual_bijective _).1
  rw [ht]
  exact PontryaginDual.ext fun κ => Circle.ext (congrArg Units.val (hs κ).symm)

omit [NeZero n] in
/-- A cocycle representing a character valued in the `n`th roots of unity has `n`th power one. -/
theorem represents_pow (t : TwoCocycle ρ) (h : Represents ρ x t) : t ^ n = 1 := by
  apply (evalDual_bijective _).1
  rw [map_one]
  apply PontryaginDual.ext
  intro κ
  change κ (t ^ n) = 1
  rw [map_pow]
  have hx := (mem_rootsOfUnity _ _).mp (x κ).property
  rw [h, ← map_pow] at hx
  exact Circle.ext (congrArg Units.val hx)

variable {S : Type w} [CommGroup S] [TopologicalSpace S]
  (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
  (hd : BoundedCochainLifting ρ q) (t : TwoCocycle ρ)
  (b : BoundedPairs ρ q) (hb : negativeDifferential ρ q b = t)

private def cochainQuotient (hb : negativeDifferential ρ q b = t)
    (c : ParameterCochain t q) : ordinaryCocycles ρ q :=
  ⟨c.val / (BoundedPairs.rep ρ q b).val.2, by
    intro w v
    have h := (BoundedPairs.rep ρ q b).property.2 w v
    change (BoundedPairs.rep ρ q b).val.1 = t at hb
    rw [hb] at h
    simp only [ContinuousMap.div_apply, c.property, h, smul_div', mul_div_mul_right_eq_div,
      div_mul_div_comm]⟩

include hL hb in
private theorem cochainOrdinaryEquiv :
    ∃ E : CochainClasses t q ≃ (S →ₜ* ℂˣ),
      ∀ c : ParameterCochain t q, E (Quot.mk _ c) = L (cochainQuotient ρ q t b hb c) := by
  let B := (BoundedPairs.rep ρ q b).val.2
  let f := cochainQuotient ρ q t b hb
  have he (c d : ParameterCochain t q) :
      L (f c) = L (f d) ↔ DiffersByBoundary t q c d := by
    rw [hL.2.1]
    apply exists_congr
    intro a
    apply forall_congr'
    intro w
    change d.val w / B w = a * (c.val w / B w) * (q w • a⁻¹) ↔ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_left_inj]
  let g : CochainClasses t q → (S →ₜ* ℂˣ) :=
    Quot.lift (fun c => L (f c)) (fun c d => (he c d).mpr)
  have hg : Function.Bijective g := by
    constructor
    · intro u v
      refine Quot.inductionOn u ?_
      intro c
      refine Quot.inductionOn v ?_
      exact fun d h => Quot.sound ((he c d).mp h)
    · intro φ
      obtain ⟨z, rfl⟩ := hL.1 φ
      let c : ParameterCochain t q := ⟨B * z.val, by
        intro w v
        have h : B (w * v) = B w * (q w • B v) * lCocycle t (q w,q v) := by
          rw [← hb]
          exact (BoundedPairs.rep ρ q b).property.2 w v
        simp only [ContinuousMap.mul_apply, h, z.property w v, smul_mul']
        ac_rfl⟩
      refine ⟨Quot.mk _ c, congrArg L ?_⟩
      apply Subtype.ext
      change B * z.val / B = z.val
      exact mul_div_cancel_left _ _
  exact ⟨Equiv.ofBijective g hg, fun _ => rfl⟩

variable [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]

omit [NeZero n] in
include hb in
private theorem ordinaryOverEquiv (hx : Represents ρ x t) :
    let D := universalTorusExtension ρ q L hL hd
    ∃ E : (S →ₜ* ℂˣ) ≃ CharacterOver D.inl ((rootsOfUnity n ℂ).subtype.comp x.toMonoidHom),
      ∀ χ p, (E χ).val p = Circle.toUnits (p.val.2 b) * χ (D.rightHom p) := by
  let D := universalTorusExtension ρ q L hL hd
  let U := unitaryCorrespondence ρ q L hL
  let d := negativeDifferential ρ q
  let ι : Circle →ₜ* ℂˣ :=
    ⟨Circle.toUnits, Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val⟩
  let π : UniversalTorusCover ρ q L hL →ₜ* S :=
    ⟨D.rightHom, continuous_fst.comp continuous_subtype_val⟩
  let A := CharacterOver D.inl ((rootsOfUnity n ℂ).subtype.comp x.toMonoidHom)
  let f : (S →ₜ* ℂˣ) → A := fun χ => ⟨(ι.comp (dualEvaluation d U b)) * (χ.comp π), by
    intro κ
    change Circle.toUnits (κ (negativeDifferential ρ q b)) * χ 1 = (x κ : ℂˣ)
    rw [map_one, mul_one, hb, hx]⟩
  have hf : Function.Bijective f := by
    constructor
    · intro χ ψ h
      apply DFunLike.ext
      intro s
      obtain ⟨p, rfl⟩ := D.rightHom_surjective s
      apply mul_left_cancel (a := Circle.toUnits (p.val.2 b))
      exact DFunLike.congr_fun (congrArg Subtype.val h) p
    · intro φ
      have he := (dualPullbackExact _ _ _ d U hd).2.2 b φ.val
      obtain ⟨χ, hχ, _⟩ := he.mp (by
        intro κ
        change φ.val (D.inl κ) = Circle.toUnits (κ (negativeDifferential ρ q b))
        rw [φ.property, hb]
        exact hx κ)
      exact ⟨χ, Subtype.ext (DFunLike.ext _ _ fun p => (hχ p).symm)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ _ => rfl⟩

omit [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S] in
/-- Change of bounded lift is compensated by the kernel condition of the pullback. -/
private theorem changeLift (hb : negativeDifferential ρ q b = t)
    (c : ParameterCochain t q) (b' : BoundedPairs ρ q)
    (hb' : negativeDifferential ρ q b' = t) :
    ∃ z : ordinaryCocycles ρ q,
      (∀ w, c.val w = (BoundedPairs.rep ρ q b').val.2 w * z.val w) ∧
      ∀ p : UniversalTorusCover ρ q L hL,
        Circle.toUnits (p.val.2 b) * L (cochainQuotient ρ q t b hb c) p.val.1 =
          Circle.toUnits (p.val.2 b') * L z p.val.1 := by
  let k : (negativeDifferential ρ q).ker := ⟨b / b', by
    rw [MonoidHom.mem_ker, map_div, hb, hb', div_eq_one]⟩
  let z := cochainQuotient ρ q t b hb c
  refine ⟨kernelCocycle ρ q k * z, ?_, ?_⟩
  · intro w
    let B := (BoundedPairs.rep ρ q b).val.2 w
    let B' := (BoundedPairs.rep ρ q b').val.2 w
    change c.val w = B' * (B / B' * (c.val w / B))
    rw [← mul_assoc, mul_div_cancel, mul_div_cancel]
  · intro p
    have hk : Circle.toUnits (p.val.2 (b / b')) = L (kernelCocycle ρ q k) p.val.1 := by
      change Circle.toUnits (p.val.2 k.val) = _
      rw [p.property k]
      exact Units.ext rfl
    rw [map_div, map_div] at hk
    rw [map_mul, ContinuousMonoidHom.mul_apply, ← hk, ← mul_assoc, mul_div_cancel]

omit [NeZero n] in
private theorem torusCorrespondence (hx : Represents ρ x t) (hg : LGroupAt t q)
    (hf : let D := universalTorusExtension ρ q L hL hd
          let R := torusExtension ρ q L hL hd x
          ∃ j : GenuineCharacter R.inl ≃
              CharacterOver D.inl ((rootsOfUnity n ℂ).subtype.comp x.toMonoidHom),
            ∀ θ p, (j θ).val p = θ.val (toFinitePushout D (universalTorusCentral ρ q L hL hd) x p)) :
    TorusCorrespondenceAt ρ q L hL hd x t := by
  obtain ⟨b, hb⟩ := hd t
  obtain ⟨E, hE⟩ := cochainOrdinaryEquiv ρ q L hL t b hb
  obtain ⟨F, hF⟩ := ordinaryOverEquiv ρ q x L hL hd t b hb hx
  obtain ⟨j, hj⟩ := hf
  let e := (E.trans F).trans j.symm
  refine ⟨e, ?_, ?_⟩
  · intro c b' hb'
    obtain ⟨z, hz, he⟩ := changeLift ρ q L hL t b hb c b' hb'
    refine ⟨z, hz, fun p => ?_⟩
    rw [← hj]
    change (j (j.symm (F (E _)))).val p = _
    rw [j.apply_symm_apply, hF, hE]
    exact he p
  · obtain ⟨u, hu, _, v, hv⟩ := hg.2.2
    refine ⟨e.symm.trans v, fun c => ⟨u c, hu c, ?_⟩⟩
    rw [Equiv.trans_apply, e.symm_apply_apply, hv]

/-- Given the L-group comparison, construct the cover correspondence over a locally compact
Hausdorff abelian group using ordinary torus duality and bounded cochain lifting. -/
theorem torusCoverAt (hg : ∀ t : TwoCocycle ρ, LGroupAt t q) : TorusCoverAt ρ q L hL hd := by
  obtain ⟨hc, hses, _⟩ := dualPullbackExact _ _ _ (negativeDifferential ρ q)
    (unitaryCorrespondence ρ q L hL) hd
  let D := universalTorusExtension ρ q L hL hd
  have : LocallyCompactSpace (UniversalTorusCover ρ q L hL) := hc
  refine ⟨inferInstance, inferInstance, hc, hses, ?_⟩
  intro m _ y
  obtain ⟨_, _, _, _, he, hcov, _, _, hf⟩ := finitePushout _ _ _ D
    (universalTorusCentral ρ q L hL hd) hses m y
  exact ⟨he, hcov, represents_unique ρ y, fun a ha =>
    ⟨represents_pow ρ y a ha, torusCorrespondence ρ q y L hL hd a ha (hg a) hf⟩⟩

/-- The torus kernel, exact sequences and genuine character correspondence. -/
theorem torusCover : TorusCoverStatement.{u,v} := by
  intro k E _ _ _ _ _ _ _ _ T hT
  refine ⟨dualPull_bijective (torusToFundamental k E T hT) (torusFundamental k E T hT).1, ?_⟩
  intro V _ _ _ π ℒ hℒ hπ
  let : TopologicalSpace (CommAlgCat.of k k) := inferInstanceAs (TopologicalSpace k)
  let : IsTopologicalRing (CommAlgCat.of k k) := inferInstanceAs (IsTopologicalRing k)
  let : T2Space (CommAlgCat.of k k) := inferInstanceAs (T2Space k)
  let : LocallyCompactSpace (CommAlgCat.of k k) := inferInstanceAs (LocallyCompactSpace k)
  have hR := hT.isConnectedReductive_of_fieldSplitting
  have := hR.smooth
  have := hR.isAffineHom
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsTopologicalGroup (TorusPoints k T) :=
    GroupScheme.affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of k k)
  have : T2Space (TorusPoints k T) :=
    GroupScheme.affinePointsT2Space T.toGrp (CommAlgCat.of k k)
  have : LocallyCompactSpace (TorusPoints k T) :=
    GroupScheme.affinePointsLocallyCompactSpace T.toGrp (CommAlgCat.of k k)
  exact torusCoverAt _ π ℒ hℒ hπ (fun a => torusLGroup k E T hT a V π)

end Langlands.Endoscopy.Cover
