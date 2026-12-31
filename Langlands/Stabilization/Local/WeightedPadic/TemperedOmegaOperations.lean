import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Representation.Unitary.CornerFormGluingProof
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.Admissibility.Extension

/-! # Direct sums of tempered twisted representations -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

namespace TemperedOmega

variable (τ σ : TemperedOmega.{u} M)

private theorem smooth_prod : IsSmooth (τ.π.representation.prod σ.π.representation) := by
  intro x
  obtain ⟨U, hu⟩ := τ.π.isSmooth x.1
  obtain ⟨V, hv⟩ := σ.π.isSmooth x.2
  refine ⟨U ⊓ V, fun g => Prod.ext ?_ ?_⟩
  · exact hu ⟨g.val, g.property.1⟩
  · exact hv ⟨g.val, g.property.2⟩

private abbrev prodRep : SmoothRep.{0,0,u} ℂ (rationalPoints M.G) :=
  SmoothRep.of (τ.π.representation.prod σ.π.representation) (smooth_prod τ σ)

open Representation.IntertwiningMap in
private theorem admissible_prod : (prodRep τ σ).IsAdmissible := by
  apply isAdmissible_of_extension (inl ℂ τ.π.representation σ.π.representation)
    (snd ℂ _ _) _ _ (smooth_prod τ σ) τ.admissible σ.admissible
  · exact fun _ _ h => congrArg Prod.fst h
  · intro x hx
    exact ⟨x.1, Prod.ext rfl hx.symm⟩

open Representation.IntertwiningMap in
private theorem length_prod : (prodRep τ σ).HasFiniteLength := by
  let i := equivLinearMapAsModule _ _ (inl ℂ τ.π.representation σ.π.representation)
  let p := equivLinearMapAsModule _ _ (snd ℂ τ.π.representation σ.π.representation)
  have he : LinearMap.range i = LinearMap.ker p := by
    ext x
    exact SetLike.ext_iff.mp (range_inl (A := ℂ) (ρ := τ.π.representation)
      (σ := σ.π.representation)) x
  obtain ⟨h₁, h₂⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp τ.length
  obtain ⟨h₃, h₄⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp σ.length
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨isNoetherian_of_range_eq_ker i p he, isArtinian_of_range_eq_ker i p he⟩

private def prodForm (b : InvariantPositiveForm τ.π.representation)
    (c : InvariantPositiveForm σ.π.representation) :
    InvariantPositiveForm (τ.π.representation.prod σ.π.representation) where
  inner x y := b.inner x.1 y.1 + c.inner x.2 y.2
  conj_inner_symm x y := by rw [map_add, b.conj_inner_symm, c.conj_inner_symm]
  re_inner_nonneg x := by
    exact add_nonneg (b.re_inner_nonneg x.1) (c.re_inner_nonneg x.2)
  add_left x y z := by
    simp only [Prod.fst_add, Prod.snd_add, b.add_left, c.add_left]
    abel
  smul_left x y z := by
    simp only [Prod.smul_fst, Prod.smul_snd, b.smul_left, c.smul_left, mul_add]
  definite x hx := by
    have he := congrArg Complex.re hx
    rw [Complex.add_re, Complex.zero_re] at he
    have h₁ : 0 ≤ (b.inner x.1 x.1).re := b.re_inner_nonneg _
    have h₂ : 0 ≤ (c.inner x.2 x.2).re := c.re_inner_nonneg _
    apply Prod.ext
    · by_contra hn
      have hp := CornerFormGluing.re_inner_self_pos b.toInnerProductCore (x := x.1) hn
      linarith
    · by_contra hn
      have hp := CornerFormGluing.re_inner_self_pos c.toInnerProductCore (x := x.2) hn
      linarith
  invariant g x y := congrArg₂ (· + ·) (b.invariant g _ _) (c.invariant g _ _)

open Representation.IntertwiningMap in
private theorem tempered_prod : TemperedConstituents M (prodRep τ σ) := by
  let : MeasurableSpace (rationalPoints M.G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints M.G ⧸ Subgroup.center _) := ⟨rfl⟩
  intro B V i p hi hp hv
  have hc : ∀ K : OpenSubgroup (rationalPoints M.G), ∃ H : OpenSubgroup (rationalPoints M.G),
      IsCompact (H : Set (rationalPoints M.G)) ∧ H ≤ K := by
    intro K
    obtain ⟨H, hHK, hH, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance _ ∅ K
    exact ⟨H, hH, hHK⟩
  have := admissibleUnitarySemisimplicity _ hc _ (prodRep τ σ).representation
    (admissible_prod τ σ) ⟨prodForm τ σ τ.unitary.choose σ.unitary.choose⟩
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp this
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property (equivLinearMapAsModule _ _ i)
    hi (equivLinearMapAsModule _ _ p)
  let T := (equivLinearMapAsModule (prodRep τ σ).representation V.representation).symm q
  have ht : Function.Surjective T := by
    intro y
    obtain ⟨x, rfl⟩ := hp y
    exact ⟨i x, LinearMap.congr_fun hq x⟩
  let l := inl ℂ τ.π.representation σ.π.representation
  let r := inr ℂ τ.π.representation σ.π.representation
  rcases Representation.IsIrreducible.surjective_or_eq_zero (T.comp l) with hl | hl
  · exact τ.tempered τ.π V (.id _) (T.comp l) (fun _ _ h => h) hl hv
  apply σ.tempered σ.π V (.id _) (T.comp r) (fun _ _ h => h) _ hv
  intro y
  obtain ⟨x, rfl⟩ := ht y
  have hz : T (l x.1) = 0 := congrArg (fun z => z x.1) hl
  have hx : l x.1 + r x.2 = x := Prod.ext (add_zero _) (zero_add _)
  refine ⟨x.2, ?_⟩
  exact (show T (l x.1 + r x.2) = T (r x.2) by rw [map_add, hz, zero_add]).symm.trans
    (congrArg T hx)

/-- The two summands have the same twisting character. -/
def directSum : TemperedOmega.{u} M where
  π := prodRep τ σ
  admissible := admissible_prod τ σ
  length := length_prod τ σ
  A := τ.A.prodCongr σ.A
  intertwines g x := Prod.ext (τ.intertwines g x.1) (σ.intertwines g x.2)
  unitary := by
    obtain ⟨b, hb⟩ := τ.unitary
    obtain ⟨c, hc⟩ := σ.unitary
    exact ⟨prodForm τ σ b c, fun x y => congrArg₂ (· + ·) (hb x.1 y.1) (hc x.2 y.2)⟩
  tempered := tempered_prod τ σ

end TemperedOmega
end Langlands.Stabilization.Local.WeightedPadic
