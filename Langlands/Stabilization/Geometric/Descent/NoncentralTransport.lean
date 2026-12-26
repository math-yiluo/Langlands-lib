import Langlands.Stabilization.Geometric.Descent.EllipticTransport
import Langlands.Stabilization.Geometric.Descent.Induction
import Langlands.Stabilization.Geometric.Descent.RationalComponentRatioProof

/-! # Passing the noncentral comparison down a central extension -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric.Descent

open GeometricRange

variable {F : Type} [Field F] [NumberField F] {G H Q R : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {r : GlobalCentralExtension H R}
    {ζ : q.globalKernel.Character} {ξ : r.globalKernel.Character}
    {T : GeometricTests ζ S} {U : GeometricTests ξ S}
    {D : DistributionBasis ζ S T} {E : DistributionBasis ξ S U}
    {M : CoefficientSystem.{0,0,0,0} F}

/-- A semisimple representative of each transported ordinary label projects
to a representative of the original label under the localized extension. -/
structure ExtensionLabels (l : GlobalCentralExtension H G) (P : BasisTransport D E) : Prop where
  project : ∀ γ : D.Γ, ∃ x ∈ (E.semisimple (P.invariant γ)).val,
    (⟨l.indicesAt S x.1, l.pointsAt S x.1 x.2⟩ : G.Points S) ∈ (D.semisimple γ).val

namespace ExtensionLabels

variable {l : GlobalCentralExtension H G} {P : BasisTransport D E}
    (L : ExtensionLabels l P)

include L in
theorem central (γ : D.Γ) : CentralΓ r E (P.invariant γ) ↔ CentralΓ q D γ := by
  obtain ⟨x, hx, hy⟩ := L.project γ
  rw [centralΓ_iff r E rationalComponentRatio _ x hx,
    centralΓ_iff q D rationalComponentRatio _ _ hy,
    ← central_projectClass_iff l rationalComponentRatio x, projectClass,
    LocalComponentClasses.central_mk_iff]

theorem transfer_mem (δ : D.ΔE) {γ : D.Γ} (h : γ ∈ (D.transfer δ).support) :
    P.invariant γ ∈ (E.transfer (P.endoscopic δ)).support := by
  obtain ⟨p, i⟩ := δ
  rw [DistributionBasis.transfer, Finsupp.support_embDomain] at h
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp h
  change (⟨P.part p, P.gamma p j⟩ : E.Γ) ∈ (E.transfer ⟨P.part p, P.delta p i⟩).support
  rw [DistributionBasis.transfer, Finsupp.support_embDomain]
  refine Finset.mem_map.mpr ⟨P.gamma p j, ?_, rfl⟩
  rw [Finsupp.mem_support_iff, ← P.repr_A, P.pull_extended, Module.Basis.equiv_symm,
    Module.Basis.equiv_apply, Equiv.symm_apply_apply]
  exact Finsupp.mem_support_iff.mp hj

include L in
theorem central_extended (δ : D.ΔE) (h : CentralΔE r E (P.endoscopic δ)) :
    CentralΔE q D δ :=
  fun γ hγ => (L.central γ).mp (h _ (transfer_mem δ hγ))

end ExtensionLabels

namespace EllipticTransport

variable (X : EllipticTransport M D E)

open scoped CategoryTheory.MonObj in
/-- Detect an ordinary basis vector by an admissible test, lift the test,
then use the Weyl tuple on its support to see admissibility upstairs. -/
theorem allowed (hw : ξ.WeylConstant S) (p : ζ.Part S) (hp : elliptic.allowed p)
    (i : D.gamma p) : elliptic.allowed (X.basis.part p) := by
  have hn : ∃ f, (D.A p i).val f ≠ 0 := by
    by_contra! h
    exact (D.A p).ne_zero i (Subtype.ext (LinearMap.ext h))
  obtain ⟨f, hf⟩ := hn
  obtain ⟨_, _, var⟩ := X.variation p hp f
  obtain ⟨g, hg, _, _, e⟩ := var {⟨p, i⟩}
  have hv : (D.A p i).val g = (D.A p i).val f := by
    simpa only [ite_true, DistributionBasis.invariant] using e ⟨p, i⟩ (Finset.mem_singleton_self _)
  have hm : ¬ Disjoint (T.support g) (ζ.locus S p) :=
    fun h => hf (hv.symm.trans ((localization D).1 _ _ _ h))
  obtain ⟨y, hy, hy'⟩ := Set.not_disjoint_iff.mp (X.basis.meets p g hm)
  obtain ⟨s, hs, hsy⟩ := hy'
  obtain ⟨j, t, he, _⟩ := s.property
  have hs' : s.val.Nonempty := by rw [he]; exact ⟨_, 1, 1, rfl⟩
  obtain ⟨x, hx⟩ := hs'
  have had : H.AdmissibleSet S (U.support (X.basis.test g)) := X.basis.adm g hg
  change H.AdmissibleSet S (ξ.locus S (X.basis.part p))
  apply Admissible.mono had
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨y, hy, (hw _ _ hs x hx y ⟨s, hs, hsy⟩).symm.trans (hw _ _ hs x hx z hz)⟩

theorem admissible (hw : ξ.WeylConstant S) (γ : D.Γ) (ha : D.admissibleΓ γ) :
    E.admissibleΓ (X.basis.invariant γ) :=
  (((localization E).2.2 hw).1 _).mpr
    (X.allowed hw γ.1 ((((localization D).2.2 X.weyl).1 γ).mp ha) γ.2)

theorem admissible_extended (hw : ξ.WeylConstant S) (δ : D.ΔE) (ha : D.admissibleΔE δ) :
    E.admissibleΔE (X.basis.endoscopic δ) := by
  have hn : (D.A δ.1).repr (D.B δ.1 δ.2) ≠ 0 :=
    (EmbeddingLike.map_ne_zero_iff).mpr ((D.B δ.1).ne_zero δ.2)
  obtain ⟨i, _⟩ := Finsupp.support_nonempty_iff.mpr hn
  exact (((localization E).2.2 hw).2.1 _).mpr
    (X.allowed hw δ.1 ((((localization D).2.2 X.weyl).2.1 δ).mp ha) i)

/-- Reduction of both assertions of Proposition 2.1 to the corresponding
assertions upstairs. No bijectivity of the extended elliptic subsets is needed. -/
theorem noncentral {b : ∀ t, M.Lower t} (hb : M.IsSolution b)
    (hI : ∀ f ∈ T.adm, (X.left b).invariantForm elliptic f =
      (X.right b).invariantForm elliptic (X.basis.test f))
    (hw : ξ.WeylConstant S) (l : GlobalCentralExtension H G) (L : ExtensionLabels l X.basis)
    (hu : NoncentralComparison r (X.right b)) : NoncentralComparison q (X.left b) := by
  have hi := (X.support hb).2.1
  obtain ⟨hs, he⟩ := (coefficientRecursion (X.right b)).2.2.2.2.2
  constructor
  · intro γ _ ha hn
    rw [X.endoscopic hb hI γ ha, X.invariant hb hI γ ha]
    by_cases h : X.basis.invariant γ ∈ (X.right b).ΓEell
    · exact hu.1 _ h (X.admissible hw γ ha) (mt (L.central γ).mp hn)
    have ha' : (X.right b).aEndEll (X.basis.invariant γ) = 0 :=
      by_contra fun ne => h ((he hi).2 _ ne)
    exact ha'.trans (by_contra fun ne => h (hs (hi.1 _ (Ne.symm ne)).1))
  · intro h δ hd ha hn ho
    rw [X.stable hb hI h δ ha]
    by_cases he' : X.basis.endoscopic δ ∈ (X.right b).ΔEell
    · exact hu.2 _ _ he' (X.admissible_extended hw δ ha) (mt (L.central_extended δ) hn)
        (fun h' => ho ⟨hd, (X.basis.stable_iff δ).mp h'.2⟩)
    exact by_contra fun ne => he' ((he hi).1 _ ne)

end EllipticTransport
end Langlands.Stabilization.Geometric.Descent
