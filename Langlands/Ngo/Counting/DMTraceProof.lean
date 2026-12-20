import Langlands.Ngo.Counting.DMTrace
import Langlands.Ngo.Counting.DMComparisonProof
import Langlands.Ngo.Counting.DegreeLatticeProof
import Langlands.Ngo.Counting.DegreeSchemeProof

/-! # Twisted stack counts from compact traces on coarse schemes -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupoidCardinality
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

universe u v

/-- Transfer finiteness in all positive degrees before choosing a character.
The fixed neutral factor is the same on both sides of the comparison. -/
private theorem compareDegreeMass
    {k : Type u} [Field k] [Finite k] {D : StackDiagram k}
    (hD : IsDMWithQuasiCompactDiagonal k D)
    {G : CommGroupScheme (Spec (.of k))} [LocallyOfFiniteType G.X.hom]
    {X : Over (Spec (.of k))} {a : SchemeAction G.toGrp X}
    {π : isoClasses D ⟶ (AlgebraicSpace.schemeYoneda _).obj X}
    (hπ : IsCoarseSpace (A := (AlgebraicSpace.schemeToSpace _).obj X) π)
    (A : GeometricStackAction k D G a π)
    (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n)) :
    ∃ h : ∀ n : ℕ, 0 < n → IsFinite (A.Twists n),
      ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
        (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
        (n : ℕ) (hn : 0 < n),
        A.degreeMass χ hχ n (h n hn) = degreeMass k G a χ hχ n (hf n hn) := by
  have cmp := fun n hn => dmComparison.{u,v} k D hD G X a π hπ A n hn (hf n hn)
  refine ⟨fun n hn => (cmp n hn).choose, ?_⟩
  intro K _ _ χ hχ n hn
  unfold GeometricStackAction.degreeMass
  rw [(cmp n hn).choose_spec K χ hχ]
  rfl

/-- Compute the normalized twisted mass by powers of one family of geometric
Frobenius operators on the coarse scheme or on its lattice quotient. -/
theorem dmTrace : DMTraceStatement.{u,v} := by
  intro ℓ _ k _ _ _ _ _ _ D hD G _ X _ a π hπ A c σ
  constructor
  · intro _ _ _
    obtain ⟨hf, hscheme⟩ := degreeScheme ℓ k G X a
    obtain ⟨h, hm⟩ := compareDegreeMass.{u,0} hD hπ A hf
    refine ⟨h, ?_⟩
    intro κ hκ
    obtain ⟨F, hF, ht⟩ := hscheme κ hκ
    exact ⟨F, hF, fun n hn => (hm _ (κ.comp c) hκ n hn).trans (ht n hn)⟩
  · intro _ L Q _ _ q hq Y _ _ _ r hstab hr d σQ
    obtain ⟨b, hf, hb, hlattice⟩ := degreeLattice.{u,v} ℓ k G Q L q hq X Y a r hstab hr
    obtain ⟨h, hm⟩ := compareDegreeMass.{u,v} hD hπ A hf
    refine ⟨b, h, hb, ?_⟩
    intro K _ eK χ hχ hL
    have : CharZero K := eK.symm.toRingHom.charZero
    obtain ⟨ξ, hξ, hqξ, F, hF, ht⟩ := hlattice K eK χ hχ hL
    exact ⟨ξ, hξ, hqξ, F, hF, fun n hn => (hm K χ hχ n hn).trans (ht n hn)⟩

end Langlands.Ngo.Counting
