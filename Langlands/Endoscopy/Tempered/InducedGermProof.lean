import Langlands.Endoscopy.Tempered.InducedGermStatement
import Langlands.Endoscopy.Tempered.WeilTransferProof
import Langlands.Endoscopy.Generic.GermGeometryProof
import Langlands.Endoscopy.Generic.GermTestProof
import Langlands.Representation.Whittaker.BruhatHeredityProof
import Langlands.Representation.Whittaker.Transport

/-! # Whittaker lines and geometric transfer in split induced representations -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker Induction
open Langlands.Endoscopy.Generic

universe g h i j a x v w o p k l r s u

/-- Projecting onto one occurrence embeds its functional space into
the functional space of the entire induction. -/
theorem Splitting.functional_line {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {R : Representation ℂ G V}
    (D : Splitting.{g,v,x,i} R) (U : Subgroup G) (χ : U →* ℂˣ)
    (hdim : Nontrivial (functionals U χ R) → Module.finrank ℂ (functionals U χ R) = 1)
    (a : D.I) (Ω ℓ : functionals U χ (D.rep a)) (hne : Ω.val ≠ 0) :
    ∃ c : ℂ, ℓ = c • Ω := by
  let f := functionalsComap (N := U) (θ := χ) (D.proj a)
  have hf : Function.Injective f := by
    intro η ζ h
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    have eq := LinearMap.congr_fun (congrArg Subtype.val h) (D.inc a y)
    change η.val (D.proj a (D.inc a y)) = ζ.val (D.proj a (D.inc a y)) at eq
    rwa [D.retract] at eq
  have hΩ : f Ω ≠ 0 := fun he => hne (congrArg Subtype.val (hf (he.trans (map_zero f).symm)))
  have hmem : f ℓ ∈ Submodule.span ℂ {f Ω} := by
    rw [(finrank_eq_one_iff_of_nonzero _ hΩ).mp (hdim ⟨_, _, hΩ⟩)]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  exact ⟨c, hf (by rw [map_smul, hc])⟩

set_option maxHeartbeats 1200000 in
/-- The source multiplicity bound follows from the Levi bound by Bruhat heredity,
and the Kottwitz identities normalize the Fourier transfer factor, so the
geometric comparison and its regular test apply to every occurrence. -/
theorem inducedGerm : InducedGermStatement.{g,h,i,j,a,x,v,w,o,p,k,l,r,s,u} := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ _ _ L _ _ P q δ U χ N ξ
    cells J _ ρ W hs hm R D H _ _ _ _ _ _ _ _ _ ν _ _ _ A _ σ M O _ B _ U' χ' T
  obtain ⟨hP, hU, hC, hlim, hker, hgeom⟩ := cells
  have line (b : FixedClass ρ W) (hb : Nontrivial (functionals U χ (R b))) :
      Module.finrank ℂ (functionals U χ (R b)) = 1 := by
    let e := (Whittaker.bruhatHeredity P U q δ χ N ξ (ρ.rep b.val)
      hP hU hC hlim hker hgeom (hs b.val)).some
    exact e.finrank_eq.symm.trans (hm b.val (e.toEquiv.nontrivial_congr.mpr hb))
  have src : GermModel.Lattices.{g,max j i,x,o,k,r} T.A T.a₀ U χ := by
    refine ⟨T.source, ?_⟩
    rintro ⟨b, i⟩
    exact (D b).functional_line U χ (line b) i
  have norm : fourierTransferFactor ψ T.A.β T.B.β * T.Δ T.a₀ = 1 := by
    rw [T.orbit]
    let E := T.forms
    exact (weilTransfer.2 ψ T.A.β T.B.β E.qS E.q E.Q E.q' E.Q' E.e E.e'
      E.common E.extra E.εS E.εT E.εT' E.Δw E.Δs E.Δopp E.nonsingular
      E.decomp E.decomp' E.rescale E.rescale' E.related E.whittaker E.opposite).2
      T.kottwitz.1 T.kottwitz.2
  refine ⟨norm, ?_⟩
  let := T.act
  let := T.act'
  let := T.linear
  let := T.linear'
  have hint := T.integrals
  rw [← eq_inv_of_mul_eq_one_left norm] at hint
  obtain ⟨_, _, E, hA, hB, hr, hd, ht, hf, hl⟩ :=
    germGeometry ψ μ ν (occurrenceFamily D) σ T.A T.B U χ U' χ' T.a₀ T.forms T.Δ
      T.f T.f' T.X T.Z M T.rank T.q₀ T.c T.fiber T.fiber' src T.target T.kottwitz
      T.orbit T.volumes hint T.dim T.dim' T.matching T.small T.radius T.ray T.slices T.slices'
  exact ⟨E, hA, hB, hr, hd, ht, hf, hl,
    germTest ψ μ ν (occurrenceFamily D) σ M U χ U' χ' E⟩

end Langlands.Endoscopy.Tempered
