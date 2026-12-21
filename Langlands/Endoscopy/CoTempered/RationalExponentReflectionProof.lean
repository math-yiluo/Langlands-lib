import Langlands.Endoscopy.CoTempered.AubertLeviTransport
import Langlands.Endoscopy.CoTempered.AubertGLReflectionProof
import Langlands.Endoscopy.CoTempered.RationalTransportProof

/-! # Reflection of exponents from the rational Aubert identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.CoTempered
open GroupScheme Aubert.General Aubert.General.RationalPointFamily WeylBranchPieces GeneralLinear

universe u v
namespace AubertLevi
variable {F E G : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field E] (T : LocalFieldData E)
  [Group G] [TopologicalSpace G] (D : RationalRealization F G)

/-- A supercuspidal subquotient on the first factor of a detected term
persists in the original representation of the Levi, with some second factor. -/
theorem recover_product (J : Finset D.chart.Roots) {n : ℕ} (hn : 0 < n)
    {H : Type u} [Group H] [TopologicalSpace H] :
    letI := T.topology
    ∀ (e : stdLevi D J ≃ₜ* GeneralLinear n E × H), StandardBlocks (D := D) J e →
    ∀ (B : SmoothRep.{0,u,max (u+1) v} ℂ (stdLevi D J))
      (X : SmoothRep.{0,u,max (u+1) v} ℂ (stdLevi D J)),
      X.IsIrreducible → X.IsAdmissible → SmoothRep.IsSubquotient X B →
    ∀ (I : Finset J), ((innerTerm D J I).obj X).IsAdmissible →
    ∀ (τ : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear n E)), τ.IsIrreducible →
      IsSupercuspidal τ.representation →
      IsSubquotient (((innerTerm D J I).obj X).representation.comp (first e)) τ.representation →
      ∃ σ : SmoothRep.{0,u,max (u+1) v} ℂ H, (productAction e τ σ).IsIrreducible ∧
        IsSubquotient B.representation (productAction e τ σ) := by
  let := T.topology
  intro e hb B X hi ha hx I had τ ht hsc hs
  let := (canonicalStandardLevi_isClosed D.chart.i D.chart.ν J).locallyCompactSpace
  obtain ⟨_, _, _, _⟩ := second_topology e
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups _ (innerClosed D J I)
    (canonicalStandardLeviUnipotent_isLimitOfCompactSubgroups D.chart.reductive D.chart.i D.chart.ν
      D.chart.maximal D.chart.generic J I)
  obtain ⟨_, σ, _, _, ⟨q⟩⟩ := cuspidalTerm.{u,max (u+1) v} T hn e (innerDecomp D J I)
    (innerClosed D J I) hδ (hb I) X τ hi ha ht hsc had hs
  exact ⟨σ, CyclicExtraction.irreducible_of_equiv q hi,
    (SmoothRep.isSubquotient_iff_representation.mp hx).of_equiv_right q⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [Algebra F E]

/-- Read an observed tensor constituent in the product coordinates of the
standard Levi. -/
theorem standard_product [TopologicalSpace E] {P : Subgroup G} {L : ClassicalLevi E P}
    (A : L.RationalData D) (π : SmoothRep.{0,u,max (u+1) v} ℂ G)
    (ρ : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear L.k E))
    (σ : SmoothRep.{0,u,max (u+1) v} ℂ L.H) (ho : L.Occurs π ρ σ) :
    (productAction (coordinates A rfl rfl) ρ σ).IsIrreducible ∧
    IsSubquotient (jac D A.J π).representation (productAction (coordinates A rfl rfl) ρ σ) :=
  (A.occurs_standard_iff π ρ σ).mp ho

/-- Return from the associated standard coordinates to the actual maximal
parabolic, transporting both the simple-root index and the GL size. -/
theorem realize_twist {P : Subgroup G} (π : SmoothRep.{0,u,max (u+1) v} ℂ G) (s : ℝ) :
    letI := T.topology
    ∀ {L : ClassicalLevi E P} (B : L.RationalData D) {J : Finset D.chart.Roots} (hJ : B.J = J)
      {n : ℕ} (hn : L.k = n) (τ τ₀ : SmoothRep.{0,u,max (u+1) v} ℂ (GeneralLinear n E))
      (σ : SmoothRep.{0,u,max (u+1) v} ℂ L.H),
      τ₀.IsIrreducible → IsSupercuspidal τ₀.representation → IsUnitarizable τ₀.representation →
      IsDetTwist T τ.representation τ₀.representation s →
      (productAction (coordinates B hJ hn) τ σ).IsIrreducible →
      IsSubquotient (jac D J π).representation (productAction (coordinates B hJ hn) τ σ) →
      L.OccursTwist T π (fun _ => True) s := by
  let := T.topology
  intro L B J hJ n hn
  subst J n
  intro τ τ₀ σ hi hc hu ht hy hs
  exact ⟨τ, τ₀, σ, hi, hc, hu, trivial, ht, (B.occurs_standard_iff π τ σ).mpr ⟨hy, hs⟩⟩

end AubertLevi
open AubertLevi

set_option maxHeartbeats 650000 in
/-- A rational Aubert pair has reflected supercuspidal Jacquet exponents. -/
theorem rationalExponentReflection : RationalExponentReflectionStatement.{u,v} := by
  intro F E G _ _ _ _ _ T _ _ _ _ _ _ _
  let := T.topology
  intro C R c hc hc' hop π π' _ _ _ _ hdual s hs
  obtain ⟨P, hP, ρ, ρ₀, σ, hi, hsc, hu, _, ht, ho⟩ := hs
  have hn : 0 < (C.levi P hP).k := (C.levi P hP).pos
  obtain ⟨w, hw, Q, hQ, B, hJ, hk, hb, b, hf⟩ := hop P hP
  let e := coordinates B hJ hk
  let e₀ := coordinates (R.data P hP) rfl rfl
  let t := transport R.toRationalRealization (R.data P hP).J w hw
  let a := dualAction (C.levi P hP).k c.toRingEquiv hc hc'
  obtain ⟨_, _, hτ, hcus, hτ₀, hcus₀, hunit, htwist, _⟩ :=
    glReflection.{u,max (u+1) v} T hn c.toRingEquiv hc hc' ρ ρ₀ s hi hsc hu ht
  have hY := standard_product R.toRationalRealization (R.data P hP) π ρ σ ho
  let Y := SmoothRep.of (productAction e₀ ρ σ) (smooth_subquotient _ _ hY.2)
  have hy : SmoothRep.IsSubquotient Y (jac R.toRationalRealization (R.data P hP).J π) :=
    SmoothRep.isSubquotient_iff_representation.mpr hY.2
  obtain ⟨hA, hB, z, he⟩ := jacquet_class R.toRationalRealization (R.data P hP).J w hw π π' hdual
  obtain ⟨X, hX, hXa, hXs, I, had, hZ⟩ :=
    levi_detect_term R.toRationalRealization (opposite R.toRationalRealization (R.data P hP).J) t
      (jac R.toRationalRealization (R.data P hP).J π) Y
      (jac R.toRationalRealization (opposite R.toRationalRealization (R.data P hP).J) π') hA hB z he hY.1 hy
  let Z := (innerTerm.{u,v} R.toRationalRealization (opposite R.toRationalRealization (R.data P hP).J) I).obj X
  have hfirst := transported_first t e₀ ρ σ hY.1 a b (first e) hf Z
    (smooth_subquotient _ _ hY.2) hZ
  have recover := recover_product T R.toRationalRealization
    (opposite R.toRationalRealization (R.data P hP).J) hn (coordinates B hJ hk) hb
  have factor := recover
    (jac R.toRationalRealization (opposite R.toRationalRealization (R.data P hP).J) π')
    X hX hXa hXs I had
  have reflect := factor (SmoothRep.pullback a ρ) hτ hcus
  obtain ⟨σ', hσ', hs'⟩ := reflect hfirst
  exact ⟨Q, hQ, realize_twist T R.toRationalRealization π' (-s) B hJ hk (SmoothRep.pullback a ρ)
    (SmoothRep.pullback a ρ₀) σ' hτ₀ hcus₀ hunit htwist hσ' hs'⟩

end Langlands.Endoscopy.CoTempered
