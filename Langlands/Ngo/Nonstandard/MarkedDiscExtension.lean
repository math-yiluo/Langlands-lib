import Langlands.Ngo.Hitchin.LinearFlatJetEvaluation
import Langlands.Ngo.Hitchin.Cameral

/-! # Extending the formal coordinates at prescribed points -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Nonstandard.MarkedDisc
open Hitchin Hitchin.JetFlat

variable {k K L Ω : Type u} [Field k] [Field K] [Field L] [Field Ω]
    {X : Over (sp k)} {t : sp K ⟶ sp k} {σ : sp L ⟶ sp k}

/-- A morphism from the truncated disc over `L` is closed in an affine
scheme if the original truncation and the new constants factor through it. -/
theorem closed_of_factors (φ : K →+* L) {N : ℕ} {S : Scheme.{u}} [IsAffine S]
    (j : sp (Tr L N) ⟶ S) (f : S ⟶ sp (Tr K N)) (g : S ⟶ sp L)
    (hf : j ≫ f = sm (tm φ N)) (hg : j ≫ g = sm (incl L N)) : IsClosedImmersion j := by
  apply IsClosedImmersion.of_surjective_of_isAffine
  intro a
  obtain ⟨c, hc⟩ := scalar_expansion (N := N) φ a
  refine ⟨∑ m : Fin N, g.appTop (scalar (c m)) *
    f.appTop (scalar (q K N (PowerSeries.X ^ m.val))), ?_⟩
  rw [hc, map_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [map_mul, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (f.appTop),
    ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, hf, hg, app_scalar]

variable (d : FormalDisc X t) (φ : K →+* L) (h : sm φ ≫ t = σ)

/-- The square of extended and original discs over the two curve fibres. -/
theorem extend_map :
    d.extend φ h ≫ ((Over.pullback X.hom).map (Over.homMk (sm φ) h : Over.mk σ ⟶ Over.mk t)).left =
      sm (PowerSeries.map φ) ≫ d.map := by
  change _ ≫ pullback.lift _ _ _ = _
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, d.over]
    change pullback.lift _ _ _ ≫ pullback.fst _ _ ≫ sm φ = sm _ ≫ sm _
    rw [pullback.lift_fst_assoc, sm_comp, sm_comp]
    congr 1
    ext a
    simp
  · rw [Category.assoc, pullback.lift_snd]
    exact (pullback.lift_snd _ _ _).trans (Category.assoc _ _ _).symm

/-- Factor the truncation through the base change of the original closed
immersion, then use the two projections to establish closedness. -/
theorem closed_truncation (N : ℕ) :
    IsClosedImmersion (sm (q L N) ≫ d.extend φ h) := by
  let a : Over.mk σ ⟶ Over.mk t := Over.homMk (sm φ) h
  let j := ((Over.pullback X.hom).map a).left
  let i := sm (q K N) ≫ d.map
  let u := sm (q L N) ≫ d.extend φ h
  have hi : IsClosedImmersion i := d.isClosedImmersion N
  have hj : IsAffineHom j := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (family_isPullback X a).flip (inferInstanceAs (IsAffineHom (sm φ)))
  have : IsAffine (pullback i j) := isAffine_of_isAffineHom (pullback.fst i j)
  have hu : sm (tm φ N) ≫ i = u ≫ j := by
    unfold i u j a
    rw [Category.assoc (sm (q L N)), extend_map, ← Category.assoc, ← Category.assoc,
      sm_comp, sm_comp]
    rfl
  let l := pullback.lift _ _ hu
  have hl : IsClosedImmersion l := by
    refine closed_of_factors φ l (pullback.fst i j) (pullback.snd i j ≫ projection X (Over.mk σ))
      (pullback.lift_fst ..) ?_
    rw [← Category.assoc l, show l ≫ pullback.snd i j = u from pullback.lift_snd ..]
    change (sm (q L N) ≫ pullback.lift _ _ _) ≫ pullback.fst _ _ = _
    rw [Category.assoc, pullback.lift_fst, sm_comp]
    rfl
  change IsClosedImmersion u
  rw [← show l ≫ pullback.snd i j = u from pullback.lift_snd ..]
  infer_instance

/-- The chosen formal disc after extending its field of definition. -/
def extend : FormalDisc X σ where
  map := d.extend φ h
  «over» := pullback.lift_fst ..
  isClosedImmersion := closed_truncation d φ h

theorem toCurve_extend : (extend d φ h).toCurve = sm (PowerSeries.map φ) ≫ d.toCurve :=
  pullback.lift_snd ..

theorem point_extend : (extend d φ h).point = sm φ ≫ d.point := by
  rw [FormalDisc.point, toCurve_extend, FormalDisc.point, ← Category.assoc, ← Category.assoc (sm φ),
    ← Spec.map_comp, ← Spec.map_comp]
  congr 2

variable {τ : sp Ω ⟶ sp k}

theorem restrict_extend (ψ : L →+* Ω) (hψ : sm ψ ≫ σ = τ)
    (χ : K →+* Ω) (hχ : sm χ ≫ t = τ) (hc : ψ.comp φ = χ) (N : ℕ) :
    (toFamily (extend d φ h) ψ hψ N).left = (toFamily d χ hχ N).left := by
  apply pullback.hom_ext
  · exact (pullback.lift_fst ..).trans (pullback.lift_fst ..).symm
  · refine (Over.w (toFamily (extend d φ h) ψ hψ N)).trans
      (Eq.trans ?_ (Over.w (toFamily d χ hχ N)).symm)
    change sm (powerTo ψ N) ≫ (extend d φ h).toCurve = sm (powerTo χ N) ≫ d.toCurve
    rw [toCurve_extend, ← Category.assoc, sm_comp]
    have hpow : (powerTo ψ N).comp (PowerSeries.map φ) = powerTo χ N := by
      rw [← hc, powerTo, powerTo, PowerSeries.map_comp]
      rfl
    rw [hpow]

/-- Equal jets stay equal in arbitrary new charts on the extended discs.
The comparing sections are both defined over the final field. -/
theorem jet_eq_extend {n N : ℕ} {I J : Type u} {C : Over X.left}
    (δ : Fin n → FormalDisc X t) (a : ∀ i, DiscTrivialization C (δ i) I)
    (b : ∀ i, DiscTrivialization C (extend (δ i) φ h) J)
    (ψ : L →+* Ω) (hψ : sm ψ ≫ σ = τ) (χ : K →+* Ω) (hχ : sm χ ≫ t = τ)
    (hc : ψ.comp φ = χ) {p q : Parameter X C (Over.mk τ)}
    (he : jetTuple (N := N) χ hχ δ a p = jetTuple χ hχ δ a q) :
    jetTuple (N := N) ψ hψ (fun i => extend (δ i) φ h) b p =
      jetTuple ψ hψ (fun i => extend (δ i) φ h) b q := by
  rw [← jetEquiv_field, ← jetEquiv_field] at he ⊢
  have hre := (jetEquiv δ a χ N).injective he
  apply congrArg
  funext i
  apply Over.OverMorphism.ext
  change (toFamily (extend (δ i) φ h) ψ hψ N).left ≫ p.left =
    (toFamily (extend (δ i) φ h) ψ hψ N).left ≫ q.left
  rw [restrict_extend _ φ h ψ hψ χ hχ hc]
  exact congrArg CommaMorphism.left (congrFun hre i)

end Langlands.Ngo.Nonstandard.MarkedDisc
