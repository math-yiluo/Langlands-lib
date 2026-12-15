import Langlands.Representation.RealReductive.SingularCartanFacet
import Langlands.Representation.RealReductive.SingularCorootPair
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ThetaStableCartanPolynomialBound
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.CompactCartanWallShift

/-! # Reduction of singular Cartan support to one Cayley step -/
noncomputable section
open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Filter
open scoped Classical ContDiff Manifold TensorProduct Topology
set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "S" => (h.toSubmodule ⊓ R.pSpace)
local notation "ι" => R.splitCartanInclusion h
local notation "D" => (H →ₗ[ℂ] ℂ)

/-- Local numerator expansions in exponentials alone at the given infinitesimal
character. The orbit map need not be injective. -/
def HasSimpleCartanExpansions (R : RealReductiveGroup A G) (θ : G → ℂ)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (hh : R.IsThetaStableCartan 𝔥)
    (ν : R.cartanSliceSubalgebra 𝔥 →ₗ[ℂ] ℂ), R.cartanSliceParameterCharacter hh.1 ν = χ →
    ∀ {X : R.cartanSliceSubalgebra 𝔥}, IsRealRegular (R.cartanSliceSubalgebra 𝔥) X →
      ∀ (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔥) X) (C : WeightBasis (R.cartanSliceSubalgebra 𝔥))
        [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra 𝔥))],
      R.HasRegularCartanNumerators B C θ (fun w : rootReflectionGroup (R.cartanSliceSubalgebra 𝔥) => w.val ν)

variable {θ ψ : G → ℂ} {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

theorem HasSimpleCartanExpansions.sub (hθ : R.HasSimpleCartanExpansions θ χ)
    (hψ : R.HasSimpleCartanExpansions ψ χ) : R.HasSimpleCartanExpansions (θ - ψ) χ := by
  intro h hh ν hχ X hX B C fin g hg hf
  obtain ⟨c,hc⟩ := hθ h hh ν hχ hX B C g hg hf
  obtain ⟨d,hd⟩ := hψ h hh ν hχ hX B C g hg hf
  refine ⟨c - d,?_⟩
  filter_upwards [hc,hd] with x hx hy
  simp only [Pi.sub_apply,mul_sub,hx,hy,sub_mul,Finset.sum_sub_distrib]

variable [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
local notation "χ₀" => R.compactCartanCentralCharacter ht hΔ lam

omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem orbit_form (hh : R.IsThetaStableCartan h) (ν : D) (w : W) :
    ∃ μ : h →ₗ[ℝ] ℂ, R.cartanSliceForm h μ = w.val ν ∧
      R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm h μ) = R.cartanSliceParameterCharacter hh.1 ν := by
  obtain ⟨μ,he⟩ := (R.cartanSliceFormEquiv h).surjective (w.val ν)
  exact ⟨μ,he,((R.cartanSliceParameterCharacter_eq_iff hh.1 _ _).mpr ⟨w,he.symm⟩).symm⟩

omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
private theorem inverse_normal_zero (hh : R.IsThetaStableCartan h)
    {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α) (ν : h →ₗ[ℝ] ℂ)
    (hp : HasRealCorootValuesOnePair (R.complexCartanForm ν))
    (hz : R.sliceSplitRate (R.cartanSliceForm h ν) = 0) :
    P.inverseCayleyForm hh.1 ν (P.inverseCayleyNormal hh.1) = 0 := by
  have he : R.cartanSliceForm h ν P.sliceCoroot = 0 := by
    refine Complex.ext ?_ (P.sliceCoroot_im_zero hp)
    have hn := P.sliceSplitRate_normal (R.cartanSliceForm h ν)
    rw [hz,LinearMap.zero_apply] at hn
    change _ = (0 : ℝ)
    linarith
  have hn := P.inverseCayleyWeyl_normal hh.1 ν 1
  rw [map_one] at hn
  erw [he,mul_zero] at hn
  let F := P.inverseCayleyCartan hh.1
  let N := P.inverseCayleyNormal hh.1
  have hx := R.cartanSliceForm_apply_transport F (P.inverseCayleyForm hh.1 ν) (R.complexCartanOne N)
  rw [R.complexCartanForm_one] at hx
  exact hx.symm.trans hn

/-- It suffices to test compact Cartans and the single Cayley steps from compact
Cartans for which the compact parameter can vanish in the normal direction. -/
theorem vanishesOnRegularCartan_of_one_pair
    (hp : HasRealCorootValuesOnePair (R.complexCartanForm lam))
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (hloc : R.HasSimpleCartanExpansions θ χ₀)
    (hc : ∀ b, R.IsCompactCartan b → R.VanishesOnRegularCartan b θ)
    (hw : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b)
      {α : b →ₗ[ℝ] ℂ}, R.IsRealCartanRoot b α → ∀ (P : R.RealCartanRootTriple b α)
      (hf : R.IsCompactCartan (P.inverseCayleyCartan hb.1)) (μ : P.inverseCayleyCartan hb.1 →ₗ[ℝ] ℂ),
      R.cartanSliceParameterCharacter hf.1 (R.cartanSliceForm _ μ) = χ₀ →
      μ (P.inverseCayleyNormal hb.1) = 0 → R.VanishesOnRegularCartan b θ)
    (hh : R.IsThetaStableCartan h) : R.VanishesOnRegularCartan h θ := by
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hI := R.isInnerType_of_connectedSpace
  induction h using WellFounded.induction (measure (fun h : LieSubalgebra ℝ R.lieAlgebra =>
      Module.finrank ℝ ↥(h.toSubmodule ⊓ R.pSpace))).wf with
  | h b ih =>
    by_cases hb : R.IsCompactCartan b
    · exact hc b hb
    obtain ⟨α,hα⟩ := R.exists_realCartanRoot_of_not_compact ht hh hb
    obtain ⟨P⟩ := R.nonempty_realCartanRootTriple hh hα
    intro g hg hf
    by_contra hn
    let g₀ : R.zeroGroup := ⟨g,by rw [h₀]; exact Subgroup.mem_top g⟩
    let y : R.cartanSubgroup b := ⟨g₀,R.mem_cartanSubgroup.mpr hf⟩
    obtain ⟨e,he⟩ := R.exists_cartanSubgroupPolar hh
    obtain ⟨⟨k,X⟩,hy⟩ := e.surjective y
    let l : R.cartanSubgroup b := ⟨k.val,k.property.1⟩
    let d : ↥(b.toSubmodule ⊓ R.pSpace) := ⟨X.val,X.property.1,X.property.2.1⟩
    have heq : (l : G) * R.exp d.val = g := (he k X).symm.trans (congrArg (fun z : R.cartanSubgroup b => (z : G)) hy)
    let D₀ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
    obtain ⟨τ,hτ⟩ := R.exists_cartanWeightTransport hI ht hΔ hh D₀
    let ν := R.cartanSliceForm b (τ lam)
    have hS := R.isSplitCartan_cartanSliceSubalgebra b hh.1
    let : Finite (rootReflectionGroup (R.cartanSliceSubalgebra b)) := hS.finite_rootReflectionGroup
    let := Fintype.ofFinite (rootReflectionGroup (R.cartanSliceSubalgebra b))
    obtain ⟨C⟩ := hS.nonempty_weightBasis
    obtain ⟨x,hx⟩ := C.exists_isRealRegular
    obtain ⟨B⟩ := hS.nonempty_sortedWeightBasis hx
    have horb (w : rootReflectionGroup (R.cartanSliceSubalgebra b)) :
        ∃ μ : b →ₗ[ℝ] ℂ, R.cartanSliceForm b μ = w.val ν ∧
          R.cartanSliceParameterCharacter hh.1 (R.cartanSliceForm b μ) = χ₀ ∧
          HasRealCorootValuesOnePair (R.complexCartanForm μ) := by
      obtain ⟨μ,hm,he'⟩ := orbit_form hh ν w
      have hχ := he'.trans (hτ.1 lam)
      exact ⟨μ,hm,hχ,R.hasRealCorootValuesOnePair_of_character hI ht hΔ hp hh μ hχ⟩
    obtain ⟨w,hz⟩ := exists_zero_rate_of_ne_zero (k := l) (d := d) h₀ hh ν (by
      intro β Q w
      obtain ⟨μ,hm,_,hp'⟩ := horb w
      rw [← hm]
      exact Q.sliceCoroot_im_zero hp') hbound hcas (hloc b hh ν (hτ.1 lam) hx B C)
      (fun Q => ih _ (Nat.lt_of_succ_le (Q.finrank_inverseCayleyCartan_splitPart hh).le)
        (Q.isThetaStableCartan_inverseCayleyCartan hh)) k.property.2 (heq.symm ▸ hg) (heq.symm ▸ hn)
    obtain ⟨μ,hm,hχ,hp'⟩ := horb w
    rw [← hm] at hz
    have hF := P.compact_inverse_of_zero_rate ht hh hp' hz
    exact hn (hw b hh hα P hF (P.inverseCayleyForm hh.1 μ)
      ((P.inverseCayleyForm_character hh.1 μ).trans hχ) (inverse_normal_zero hh P μ hp' hz) g hg hf)

omit [T2Space G] [ConnectedSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem VanishesOnRegularCartan.of_conj (hc : R.VanishesOnRegularCartan t θ)
    (hθ : ∀ a g, R.IsRegular g → θ (a * g * a⁻¹) = θ g)
    {a : G} (ha : R.conjSubalgebra a h = t) : R.VanishesOnRegularCartan h θ := by
  intro g hg hf
  rw [← hθ a g hg]
  apply hc _ ((R.isRegular_conjugate_iff a g).mpr hg)
  rw [← ha]
  rintro _ ⟨Z,hZ,rfl⟩
  change R.adjoint (a * g * a⁻¹) (R.adjoint a Z) = R.adjoint a Z
  rw [R.adjoint_conjugate_apply,hf _ hZ]

/-- Global vanishing from the compact and singular one-step tests. -/
theorem eq_zero_of_one_pair
    (hp : HasRealCorootValuesOnePair (R.complexCartanForm lam))
    (hbound : R.HasPolynomialWeylBound θ) (hcas : R.HasRegularCasimirRepresentative θ)
    (hloc : R.HasSimpleCartanExpansions θ χ₀)
    (hθ : ∀ a g, R.IsRegular g → θ (a * g * a⁻¹) = θ g)
    (hc : R.VanishesOnRegularCartan t θ)
    (hw : ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b)
      {α : b →ₗ[ℝ] ℂ}, R.IsRealCartanRoot b α → ∀ (P : R.RealCartanRootTriple b α)
      (hf : R.IsCompactCartan (P.inverseCayleyCartan hb.1)) (μ : P.inverseCayleyCartan hb.1 →ₗ[ℝ] ℂ),
      R.cartanSliceParameterCharacter hf.1 (R.cartanSliceForm _ μ) = χ₀ →
      μ (P.inverseCayleyNormal hb.1) = 0 → R.VanishesOnRegularCartan b θ)
    (g : G) (hg : R.IsRegular g) : θ g = 0 := by
  obtain ⟨_,_,_,hs,hu⟩ := R.exists_finset_regularCartanPart R.isInnerType_of_connectedSpace
    (R.zeroGroup_eq_top_of_isCompactCartan ht)
  obtain ⟨b,hb,x,⟨hf,hr⟩,_⟩ := hu g hg
  rw [← hθ x g hg]
  refine vanishesOnRegularCartan_of_one_pair ht hΔ hp hbound hcas hloc ?_ hw (hs b hb) _ hr hf
  intro a ha
  obtain ⟨k,hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan ha ht
  exact hc.of_conj hθ hk

end Langlands.RealReductive.RealReductiveGroup
