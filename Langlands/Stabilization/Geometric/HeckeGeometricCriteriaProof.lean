import Langlands.Stabilization.Geometric.HeckeGeometricCriteria
import Langlands.Stabilization.Geometric.EllipticRationalityProof
import Langlands.Stabilization.Geometric.EllipticDetectionProof
import Langlands.Stabilization.Geometric.CoefficientInductionProof
import Langlands.Stabilization.Geometric.OrbitalGenerationProof

/-! # Geometric comparison on ordinary and admissible Hecke tests -/

noncomputable section

open Langlands.Global Langlands.GroupScheme CategoryTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricRange

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}

private def localCoeffs (G : GlobalKGroup F) (v : Place F)
    (x : (G.localGroup v).toMultipleGroup.points) : ℕ → placeCompletion F v :=
  ((weylPolynomial ((G.localGroup v).component x.1).reductive x.2).map
    (AtPlace.equiv F v).toRingHom).coeff

private theorem localCoeffs_eq {v : Place F}
    (x y : (G.localGroup v).toMultipleGroup.points) (t : Z.LocalPoints v)
    (h : (G.localGroup v).toMultipleGroup.GeometricallyConjugate (i := x.1) (j := y.1)
      x.2 (rationalPoints.map ((Z.localTorus v).embed y.1) t * y.2)) :
    localCoeffs G v x = localCoeffs G v y := by
  have he := h.weylPolynomial_eq.trans
    (weylPolynomial_mul_central _ ((Z.localTorus v).central y.1 _ t) y.2)
  unfold localCoeffs
  rw [he]

private theorem cutoffs_of_stable (w : S) (ht : T.StableCutoffs w) : T.WeylCutoffs w := by
  intro U hu f
  have hc : Z.StableClopen w.val (localCoeffs G w.val ⁻¹' U) := by
    constructor
    · intro i
      let C := (G.localGroup w.val).component i
      let := C.pointTopology
      apply hu.preimage (f := fun x : C.points => localCoeffs G w.val ⟨i, x⟩)
      apply continuous_pi
      intro n
      simp only [localCoeffs, Polynomial.coeff_map]
      exact (AtPlace.continuous_equiv w.val).comp (C.continuous_weylPolynomial_coeff n)
    · intro x y t h
      rw [Set.mem_preimage, Set.mem_preimage, localCoeffs_eq x y t h]
  exact ht _ hc f

private theorem fibre_of_orbital (w : S) (hd : D.StableOrbitalKernels w) :
    D.StableFibreKernels w := by
  obtain ⟨B, hB, hk⟩ := hd
  refine ⟨B, ?_, hk⟩
  intro L hL
  obtain ⟨A, hA, hvan⟩ := hB L hL
  rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, fun f _ => hvan f (by simp)⟩
  refine ⟨G.weylCoefficients S w x, fun f hf => hvan f (hf.mono_right ?_)⟩
  intro y hy
  obtain ⟨t, ht⟩ := hA y hy x hx
  exact localCoeffs_eq (G.taggedPoint S w y) (G.taggedPoint S w x) t ht

namespace CoefficientFamilies

variable (C : CoefficientFamilies.{u,v,w,r} D)

private theorem expandsOn_of_covers (k : GeometricRange) (hs : C.FormSupport k)
    (hm : C.proper.Matches) (E : Set D.Γ) (L : Set D.ΔE) (hc : C.Covers k E L) :
    C.ExpandsOn k E L := by
  obtain ⟨_, _, _, hf, ht, he⟩ := (geometricExpansion C).1 k hs
  obtain ⟨hi, hd, hr, _⟩ := he E L hc
  exact ⟨hc, hf, ht hm, hi, hd, hr⟩

private theorem orbital_criteria (hs : C.FormSupport orbital)
    (E : Set D.Γ) (L : Set D.ΔE) (hc : C.Covers orbital E L)
    (hn : D.NormalizedTests) :
    (C.CoefficientsAgree orbital E ↔ C.FormsAgree orbital) ∧
    ∀ h, C.OffStableZero orbital L ↔ C.ResidualStable orbital h := by
  obtain ⟨⟨B⟩, N, M, hsep, ho⟩ := hn
  have hv := (testMultipliers F G Z ζ S T D N M hsep ho).1
  have he := ((geometricExpansion C).1 orbital hs).2.2.2.2.2 E L hc
  obtain ⟨ha, hb⟩ := he.2.2.2.2 (ζ.weylConstant S) hv
  exact ⟨ha.symm, fun h => (hb (N.stableSpan B) h).symm⟩

private theorem locallyFinite_active (hs : C.FormSupport elliptic) :
    T.LocallyFinite C.activeEllipticParts := by
  intro X hX
  have hl := (properExpansion C elliptic hs.2.1 hs.2.2).1
  apply ((hs.1 X hX).union (hl X hX)).subset
  rintro p ⟨⟨_, h | h⟩, hx⟩
  · exact Or.inl ⟨h, hx⟩
  · exact Or.inr ⟨h, hx⟩

private theorem hecke_criteria (hi : C.EllipticInputs) (hs : C.FormSupport elliptic)
    (hr : ∀ p ∈ C.activeEllipticParts, ζ.RationalAdmissible S p)
    (hn : D.NormalizedTests) (ht : T.IsHecke) (hv : ∃ v : FinitePlace F, Sum.inr v ∈ S) :
    D.AdmissibleReplacement C.activeEllipticParts ∧ C.EllipticCriteria := by
  obtain ⟨⟨B⟩, N, M, hsep, ho⟩ := hn
  obtain ⟨K, hK⟩ := ht
  obtain ⟨v, hv⟩ := hv
  let w : S := ⟨Sum.inr v, hv⟩
  have hcmp : T.CompactModTorus := by
    rw [hK]
    exact GeometricTests.hecke_compactModTorus _ _ _ _ _
  have hcut : T.StableCutoffs w := by
    rw [hK]
    exact GeometricTests.hecke_stableCutoffs _ _ _ _ _ v hv
  have hk := fibre_of_orbital w (D.stableOrbitalKernels_of_regular N.kernel w)
  have ha := (admissibleReplacement F G Z ζ S v hv (Z.weylRegularity S)).1 T D hcmp
    (cutoffs_of_stable w hcut) hk C.activeEllipticParts (C.locallyFinite_active hs) hr
  have hvary := (testMultipliers F G Z ζ S T D N M hsep ho).1
  exact ⟨ha, (ellipticDetection F G Z ζ S (ζ.weylConstant S)).1 T D C hi hs hvary
    (N.stableSpan B) ha⟩

end CoefficientFamilies

theorem heckeGeometricCriteria : HeckeGeometricCriteriaStatement.{u,v,w,r} := by
  intro F _ _
  constructor
  · intro _ _ _ _ _ _ v
    exact ⟨cutoffs_of_stable v, fibre_of_orbital v⟩
  intro P hP hm hp
  obtain ⟨hu, hs⟩ := (coefficientInduction P).2 hP
  refine ⟨hu, ?_⟩
  intro b hb
  obtain ⟨hsup, hclosed, _⟩ := hs b hb
  constructor
  · intro i A
    have hrat := (ellipticRationality F).2 _ hclosed
      (by rintro _ ⟨j, rfl⟩; exact hp j) A (Set.mem_range_self i)
    have hi := (hsup i).1
    have hform := ((hsup i).2 elliptic).1
    have hc := ((geometricExpansion A.C).2 hi).1
    exact ⟨hrat.1, A.C.expandsOn_of_covers elliptic hform (hm i) _ _ hc,
      A.C.hecke_criteria hi hform (hrat.2.2 hi)⟩
  · intro L hi hr ht i A
    have hc := (orbitalGeneration P b L hb hi hr ht i).2.2
    have hform := ((hsup i).2 orbital).1
    exact ⟨A.C.expandsOn_of_covers orbital hform (hm i) _ _ hc,
      A.C.orbital_criteria hform _ _ hc⟩

end Langlands.Stabilization.Geometric
