import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.ParabolicEvaluation

/-! # Compact bifiniteness of limits of split samples -/

noncomputable section

open Filter Module
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v x y

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private def splitSample {ι : Type x} [Fintype ι] (shift : ι → P.splitPart) (weight : ι → ℂ) :
    (G → ℂ) →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ) where
  toFun f m := ∑ j, weight j * f ((P.splitPartExp (shift j) : G) * (m : G))
  map_add' f g := by
    funext m
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    funext m
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Pointwise limits of weighted split samples, given on a basis of a compact
translate space, define a linear map whose values on the zero Levi are compact
bifinite. The weights and split arguments may both depend on the limit parameter. -/
def ZeroLeviCompactTranslateLimitStatement : Prop :=
  ∀ (f : G → ℂ) {κ : Type y} [Fintype κ] (b : Basis κ ℂ (compactTranslateSpace R f))
    {ι : Type x} [Fintype ι] (shift : ℝ → ι → P.splitPart) (weight : ℝ → ι → ℂ)
    (F : κ → P.zeroLeviSubgroup → ℂ),
    (∀ i (m : P.zeroLeviSubgroup), Tendsto (fun t : ℝ =>
      ∑ j, weight t j * (b i : G → ℂ) ((P.splitPartExp (shift t j) : G) * (m : G)))
      atTop (𝓝 (F i m))) →
    ∃ L : compactTranslateSpace R f →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ),
      (∀ (w : compactTranslateSpace R f) (m : P.zeroLeviSubgroup), Tendsto (fun t : ℝ =>
        ∑ j, weight t j * (w : G → ℂ) ((P.splitPartExp (shift t j) : G) * (m : G)))
        atTop (𝓝 (L w m))) ∧
      ∀ w, IsKBifiniteFunction P.zeroLevi (L w)

theorem zeroLeviCompactTranslateLimit : P.ZeroLeviCompactTranslateLimitStatement := by
  classical
  intro f κ _ b ι _ shift weight F hF
  let V := compactTranslateSpace R f
  let _ : FiniteDimensional ℂ V := Module.Finite.of_basis b
  let T (t : ℝ) := (P.splitSample (shift t) (weight t)).comp V.subtype
  let L : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ) := b.constr ℂ F
  have hL (w : V) (m : P.zeroLeviSubgroup) :
      Tendsto (fun t => T t w m) atTop (𝓝 (L w m)) := by
    have hsum (A : V →ₗ[ℂ] (P.zeroLeviSubgroup → ℂ)) :
        ∑ i, b.repr w i • A (b i) m = A w m := by
      simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply] using
        congrArg (fun q : V => A q m) (b.sum_repr w)
    have hb (i : κ) : Tendsto (fun t => T t (b i) m) atTop (𝓝 (L (b i) m)) := by
      rw [show L (b i) = F i from b.constr_basis ℂ F i]
      exact hF i m
    rw [← hsum L]
    exact (tendsto_finsetSum Finset.univ fun i _ => (hb i).const_smul (b.repr w i)).congr
      (fun t => hsum (T t))
  refine ⟨L, hL, fun w => ?_⟩
  change FiniteDimensional ℂ (compactTranslateSpace P.zeroLevi (L w))
  apply Submodule.finiteDimensional_of_le (S₂ := L.range)
  apply Submodule.span_le.mpr
  rintro _ ⟨k, rfl⟩
  let a := P.zeroLeviCompactMap k.1
  let c := P.zeroLeviCompactMap k.2
  let w' : V := ⟨biTranslate (a : G) (c : G) (w : G → ℂ),
    biTranslate_mem_compactTranslateSpace f (a, c) w.property⟩
  refine ⟨w', ?_⟩
  funext m
  apply tendsto_nhds_unique (hL w' m)
  apply (hL w ((k.1 : P.zeroLeviSubgroup) * m * (k.2 : P.zeroLeviSubgroup))).congr
  intro t
  apply Finset.sum_congr rfl
  intro j _
  let e := P.splitPartExp (shift t j)
  have hc : Commute (a : G) (e : G) :=
    (P.commute_splitPartExp
      ⟨(k.1 : P.zeroLeviSubgroup), (k.1 : P.zeroLeviSubgroup).property.1⟩
      (shift t j)).map P.leviSubgroup.subtype
  change weight t j * (w : G → ℂ) ((e : G) * ((a : G) * (m : G) * (c : G))) =
    weight t j * (w : G → ℂ) ((a : G) * ((e : G) * (m : G)) * (c : G))
  rw [← mul_assoc (e : G) ((a : G) * (m : G)), ← mul_assoc (e : G) (a : G), ← hc.eq,
    mul_assoc (a : G) (e : G)]

end Langlands.RealReductive.ParabolicPair
