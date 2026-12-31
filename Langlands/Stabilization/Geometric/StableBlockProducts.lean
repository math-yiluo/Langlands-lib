import Langlands.Stabilization.Geometric.LeviGermDetection
import Langlands.Stabilization.Geometric.StableBlockGerm

/-! # Product evaluations of prescribed stable Levi basis elements -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Filter Langlands.Global Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped Classical CategoryTheory.MonObj

universe u
namespace Langlands.Stabilization.Geometric.HaarFamily
open GeometricTests RegularOrbit LeviMeasuredPlaces GermTensor

variable {F : Type u} [Field F] [NumberField F] {M G : GlobalKGroup F}
    {W : GlobalCentralTorus M} {Z : GlobalCentralTorus G} {V : Finset (Place F)}
    {ζ : W.Character} {K : ArchCompact W V} {P : HaarFamily W V}
    {hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V}
    {B : DistributionBasis ζ V (hecke ζ V hV ((centralHeight W).2.2.2 V) K)}
    (N : B.RegularNormalization) (hw : P.OnLifts N) (b : ↥B.Δ)
    (frame : V → HaarFrame.{u}) (hζ : ζ.IsUnitary)
    (l : GlobalLeviEmbedding M G) (s : Finset V)
    (hp : ∀ i, s ⊆ M.splittingCoordinates i (l.map i) V) (c : l.Center Z W)

local notation "D" => measuredPlaces K frame hζ
local notation "O" => P.fibreTests K frame hζ

/-- Local distributions on the stable fibre tests at the projected block. -/
abbrev BlockDist (K : ArchCompact W V) (P : HaarFamily W V) (p : ζ.Part V) (i : V) :=
  ↥(geometricAt (P.fibreTests K frame hζ i) (P.nearBlock p i))

/-- Simultaneous evaluation against all products of these distributions. -/
def blockValues (K : ArchCompact W V) (P : HaarFamily W V) (p : ζ.Part V) :
    P.LeviQ K frame hζ l s →ₗ[ℂ] ((∀ i, BlockDist frame hζ K P p i) → ℂ) :=
  P.leviDistribution K frame hζ l s (fun i =>
    geometricValues (P.fibreTests K frame hζ i) (P.nearBlock p i))

theorem leviRead_mem (x : P.LeviQ K frame hζ l s) :
    leviRead frame hζ l s K P x ∈ regularSpanPi (O) := by
  obtain ⟨f,rfl⟩ := (LinearMap.ker (P.leviValues frame hζ l s K)).mkQ_surjective x
  exact regular_mem (O) (D).places.embed (D).places.faithful s
    ((D).places.special l s) (D).places.ordinary f

theorem blockValues_zero (p : ζ.Part V) (x : P.LeviQ K frame hζ l s) :
    blockValues frame hζ l s K P p x = 0 ↔
      toGerm (Filter.pi (P.nearBlock p)) (leviRead frame hζ l s K P x) = 0 :=
  detect (O) (P.nearBlock p) (leviRead_mem frame hζ l s x)

local notation "T" => blockValues frame hζ l s K P (Sigma.fst (Subtype.val b))
local notation "Λ" => leviForm N b frame hζ l s hp c hw

theorem leviForm_of_blockValues (x : P.LeviQ K frame hζ l s) (hx : (T) x = 0) :
    (Λ) x = 0 := by
  obtain ⟨d,hd⟩ := leviForm_factor N hw b frame hζ l s hp c
  rw [← hd, (blockValues_zero frame hζ l s b.val.1 x).mp hx, map_zero]

/-- One linear functional on the space of tuple values evaluates the prescribed
stable distribution for every Levi class. -/
theorem block_factor :
    ∃ a : ((∀ i, BlockDist frame hζ K P b.val.1 i) → ℂ) →ₗ[ℂ] ℂ,
      ∀ x : P.LeviQ K frame hζ l s, a ((T) x) = (Λ) x := by
  have h : (Λ) ∈ LinearMap.range (T).dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,Submodule.mem_dualAnnihilator]
    exact fun x hx => leviForm_of_blockValues N hw b frame hζ l s hp c x hx
  obtain ⟨a,ha⟩ := h
  exact ⟨a,fun x => LinearMap.congr_fun ha x⟩

/-- On a finite-dimensional test space one finite row suffices simultaneously. -/
theorem block_interpolate (U : Submodule ℂ (P.LeviQ K frame hζ l s)) [FiniteDimensional ℂ U] :
    ∃ a : (∀ i, BlockDist frame hζ K P b.val.1 i) →₀ ℂ,
      ∀ x ∈ U, (Λ) x = ∑ j ∈ a.support, a j * (T) x j := by
  have h : (Λ).domRestrict U ∈ Submodule.span ℂ (Set.range fun j =>
      ((LinearMap.proj j).comp (T)).domRestrict U) := by
    apply FiniteDimensional.mem_span_of_iInf_ker_le_ker
    intro x hx
    apply leviForm_of_blockValues N hw b frame hζ l s hp c x.val
    funext j
    exact (Submodule.mem_iInf _).mp hx j
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨a,fun x hx => ?_⟩
  have e := LinearMap.congr_fun ha.symm ⟨x,hx⟩
  simp only [Finsupp.sum,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at e
  exact e

end Langlands.Stabilization.Geometric.HaarFamily
