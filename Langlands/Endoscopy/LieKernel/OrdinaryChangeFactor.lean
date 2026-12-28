import Langlands.Endoscopy.LieKernel.OrdinaryChangeNorm

/-! # Constructing the splitting invariant after changing root values

The cocycle comparison of `ADataChangeSplitting` also constructs a new
splitting invariant from the old one. The new scalars on the cover are
obtained by extending the values prescribed on the pulled-back roots. -/
noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange

open LocalDuality AlgebraicFundamentalGroup Rigid TwistedConjugacy

set_option backward.isDefEq.respectTransparency false

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {a : Choice F G} [IsAffineHom a.cover.X.hom]
  {d : GaloisPinningData F K a.cover}
  {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus}
  {sT : Multiplicative (a.lattice K) →* ℂˣ} {RH : Finset (splitCharacters F K a.torus)}
local notation "R" => rootFinset K a.inclusion
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus

private theorem Transport.extend_data (m : Transport a d e sT RH)
    (A' : splitCharacters F K a.torus → Kˣ) :
    ∃ B' : splitCharacters F K a.scTorus → Kˣ, ∀ x ∈ R, B' (pull a K x) = A' x := by
  refine ⟨Function.extend (transportedRoot d e) (A' ∘ m.r) (fun _ => 1), ?_⟩
  intro x hx
  obtain ⟨j, rfl⟩ := m.onto x hx
  rw [← m.root, (transported_injective a d e).extend_apply]
  rfl

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable [LocallyOfFiniteType a.cover.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))

set_option maxHeartbeats 800000 in
theorem change_by_norm_signs (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (hgal : IsGaloisRootPairing ρ (torusAction F K a.torus) P)
    (hs : ∀ i : I, sT (ofAdd (P.coroot i)) = 1 ↔ P.root i ∈ RH)
    {A A' : splitCharacters F K a.torus → Kˣ} {v : ℂˣ}
    (hv : IsDeltaIValue F K a d A sT v) (ha' : IsADatum ρ R A') :
    IsDeltaIValue F K a d A' sT
      (v * NormSigns.product ρ (R \ RH) (fun x => A' x / A x)) := by
  obtain ⟨hd, ha, B, _, κ, hB, ⟨z, hz, ⟨t, e, he, hw⟩, rfl⟩, hκ, hv⟩ := hv
  obtain ⟨m⟩ := exists_transport a d e P scRootPullback conjugatingIsoRoots hG hP hgal hs he
  obtain ⟨B', hB'⟩ := m.extend_data A'
  let D := m.family ha ha'
  have ho := open_kernel (K := K) a
  refine ⟨hd, ha', B', lcClass z hz * D.changeClass m.gauge ho, κ, hB', ?_, hκ, ?_⟩
  · refine ⟨mulCocycle z (D.z m.gauge), hz.mul (D.lc m.gauge ho), ⟨t, e, he, ?_⟩, rfl⟩
    intro σ
    obtain ⟨w, n, u, hn, hu, heq⟩ := hw σ
    refine ⟨w, n, u, hn, hu, ?_⟩
    change affinePointsTarget _ a.scInclusion _ (z.val σ * (D.z m.gauge).val σ) = _
    rw [mul_comm (z.val σ), map_mul, heq, m.part_change ha ha' hB hB', map_mul]
    simp only [D, mul_assoc]
  · have hdet (x) (hx : x ∈ R) : κ.val (ofAdd (D.y x)) = 1 ↔ x ∈ RH := by
      rw [hκ]
      exact m.detect x hx
    have hp := NormSigns.pairing m.gauge D ho torusGaloisCocharacterRealization
      a.scPreimage_isTorus κ hdet
    obtain ⟨p, hp', _⟩ := (torusDuality F K a.scTorus a.scPreimage_isTorus).1.2.2.2
    apply (hp' κ _ _).mp
    rw [map_mul, (hp' κ _ _).mpr hv, (hp' κ _ _).mpr hp]
    rfl

end Langlands.Endoscopy.TransferFactor.ADataChange
