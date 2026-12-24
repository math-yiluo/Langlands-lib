import Langlands.Endoscopy.Cover.GaugeLimit
import Langlands.Endoscopy.Cover.FiniteWeilMap

/-! # Inflation of a finite splitting-field gauge system -/

noncomputable section
namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality

universe u v

variable (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra F E] [Algebra K E] [IsScalarTower F K E]
  (T : CommGroupScheme (Spec (CommRingCat.of F)))
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)

/-- Restriction is an isomorphism of the analytic dual tori once the torus splits. -/
def restrictDualEquiv : AnalyticDual (torusAction F E T) ≃ₜ* AnalyticDual (torusAction F K T) := by
  let e := AddEquiv.ofBijective (cocharacterLattice.towerExtension F K E T)
    (cocharacterLattice.towerExtension_bijective F K E T hT)
  refine {
    toFun := restrictDual F K E T
    invFun := fun a => (AnalyticDual.character _).symm <|
      (AnalyticDual.character _ a).comp e.symm.toAddMonoidHom.toMultiplicative
    left_inv := ?_
    right_inv := ?_
    map_mul' := map_mul _
    continuous_toFun := ?_
    continuous_invFun := ?_ }
  · intro a
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro m
    change (AnalyticDual.character _ a) (.ofAdd (e (e.symm m.toAdd))) = _
    rw [e.apply_symm_apply]
    rfl
  · intro a
    apply (AnalyticDual.character _).injective
    apply MonoidHom.ext
    intro m
    change (AnalyticDual.character _ a) (.ofAdd (e.symm (e m.toAdd))) = _
    rw [e.symm_apply_apply]
    rfl
  · apply (continuous_induced_rng (f := AnalyticDual.coordinates (torusAction F K T))).mpr
    exact continuous_pi fun m => (continuous_apply (e m)).comp
      (show Continuous (AnalyticDual.coordinates (torusAction F E T)) from continuous_induced_dom)
  · apply (continuous_induced_rng (f := AnalyticDual.coordinates (torusAction F E T))).mpr
    exact continuous_pi fun m => (continuous_apply (e.symm m)).comp
      (show Continuous (AnalyticDual.coordinates (torusAction F K T)) from continuous_induced_dom)

variable [IsGalois F K]

include hT in
theorem restrictDual_smul (s : E ≃ₐ[F] E) (a : AnalyticDual (torusAction F E T)) :
    restrictDual F K E T (s • a) = s.restrictNormal K • restrictDual F K E T a := by
  apply (AnalyticDual.character _).injective
  apply MonoidHom.ext
  intro m
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) K
  change (AnalyticDual.character _ a) (.ofAdd (torusAction F E T s⁻¹
    (cocharacterLattice.towerExtension F K E T m.toAdd))) =
      (AnalyticDual.character _ a) (.ofAdd (cocharacterLattice.towerExtension F K E T
        (torusAction F K T (r s)⁻¹ m.toAdd)))
  rw [← map_inv]
  exact congrArg (fun x => (AnalyticDual.character _ a) (.ofAdd x))
    (cocharacterLattice.towerExtension_galois F K E T hT (r s⁻¹) s⁻¹
      (fun x => (AlgEquiv.restrictNormal_commutes s⁻¹ K x).symm) m.toAdd).symm

include hT in
theorem exists_inflated_cocycle [FiniteDimensional F K] (c : TwoCocycle (torusAction F K T)) :
    ∃ t : TwoCocycle (torusAction F E T), ∀ s r,
      restrictDual F K E T (lCocycle t (s, r)) =
        lCocycle c (s.restrictNormal K, r.restrictNormal K) := by
  let e := restrictDualEquiv F K E T hT
  let r := AlgEquiv.restrictNormalHom (F := F) (K₁ := E) K
  let f := fun x : (E ≃ₐ[F] E) × (E ≃ₐ[F] E) => e.symm (lCocycle c (r x.1, r x.2))
  have hf (s t : E ≃ₐ[F] E) : e (f (s, t)) = lCocycle c (r s, r t) := e.apply_symm_apply _
  have he (s : E ≃ₐ[F] E) (a) : e (s • a) = r s • e a := restrictDual_smul F K E T hT s a
  have hc (s t u : E ≃ₐ[F] E) : f (s, t) * f (s * t, u) = s • f (t, u) * f (s, t * u) := by
    apply e.injective
    rw [map_mul, map_mul, he, hf, hf, hf, hf, map_mul, map_mul, mul_comm]
    exact (lCocycle c).cocycle _ _ _
  refine ⟨(TwoCocycle.rep _).symm ⟨fun x => AnalyticDual.character _ (f x), ?_⟩, hf⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hr : Continuous r := continuous_restrictNormalHom_of_finiteDimensional F K E
    exact (((TwoCocycle.rep _ c).property.1.comp_continuous
      ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd))).comp
        (fun a => AnalyticDual.character _ (e.symm ((AnalyticDual.character _).symm a))))
  · intro s
    simp [f]
  · intro s
    simp [f]
  · intro s t u m
    exact DFunLike.congr_fun (congrArg (AnalyticDual.character _) (hc s t u)) (.ofAdd m)

/-- Evaluation of a character of the discrete cocycle group on a two-torsion element. -/
def signEvaluation {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {ρ : Representation ℤ Γ M} (t : TwoCocycle ρ) (ht : t ^ 2 = 1) :
    PontryaginDual (TwoCocycle ρ) →ₜ* rootsOfUnity 2 ℂ where
  toFun κ := ⟨Circle.toUnits (κ t), (mem_rootsOfUnity _ _).mpr (by
    rw [← map_pow, ← map_pow, ht, map_one, map_one])⟩
  map_one' := Subtype.ext (map_one Circle.toUnits)
  map_mul' _ _ := Subtype.ext (map_mul Circle.toUnits _ _)
  continuous_toFun := by
    have he : Continuous (fun κ : PontryaginDual (TwoCocycle ρ) => κ t) := by
      change Continuous (fun κ : TwoCocycle ρ →ₜ* Circle => κ t)
      exact continuous_eval_const t
    have hu : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
    exact (hu.comp he).subtype_mk _

include hT in
theorem inflated_cocycle_sq (c : TwoCocycle (torusAction F K T)) (hc : c ^ 2 = 1)
    (t : TwoCocycle (torusAction F E T)) (ht : ∀ s r, restrictDual F K E T (lCocycle t (s, r)) =
      lCocycle c (s.restrictNormal K, r.restrictNormal K)) : t ^ 2 = 1 := by
  apply (TwoCocycle.rep _).injective
  apply Subtype.ext
  change TwoCocycle.eval _ (t ^ 2) = TwoCocycle.eval (torusAction F E T) 1
  rw [map_pow, map_one]
  funext x
  obtain ⟨s, r⟩ := x
  rw [Pi.pow_apply, Pi.one_apply]
  apply (AnalyticDual.character (torusAction F E T)).symm.injective
  rw [map_pow, map_one]
  apply (restrictDualEquiv F K E T hT).injective
  change restrictDual F K E T (lCocycle t (s, r) ^ 2) = restrictDual F K E T 1
  rw [map_pow, ht, map_one]
  have h := congrArg (TwoCocycle.eval _) hc
  rw [map_pow, map_one] at h
  have h' := congrFun h (s.restrictNormal K, r.restrictNormal K)
  rw [Pi.pow_apply, Pi.one_apply] at h'
  exact (map_pow (AnalyticDual.character _).symm _ _).symm.trans
    ((congrArg (AnalyticDual.character _).symm h').trans (map_one _))

include hT in
theorem exists_absolutePushouts [FiniteDimensional F K] {R : Type v} [Finite R] {D : CoverDatum F K T R}
    (P : D.TitsSystem) (hP : P.Coherent) : Nonempty (P.AbsolutePushouts E) := by
  choose t ht using fun p => exists_inflated_cocycle F K E T hT (P.cocycle p)
  have hsq (p) := inflated_cocycle_sq F K E T hT (P.cocycle p) (hP.1 p) (t p) (ht p)
  exact ⟨⟨t, ht, fun p => signEvaluation (t p) (hsq p), fun _ _ => rfl⟩⟩

end Langlands.Endoscopy.Cover
