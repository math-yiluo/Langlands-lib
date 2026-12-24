import Langlands.Endoscopy.TransferFactor.ADataChangeTransport
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters
import Langlands.GroupScheme.Torus.GaloisCocharacterRealizationProof
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRootsProof

/-! # Varying the torus part of a splitting cocycle -/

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
  (m : Transport a d e sT RH)

local notation "R" => rootFinset K a.inclusion
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus
local notation "ρsc" => characterLattice.galoisRepresentation F K a.scTorus

namespace Transport

private theorem negative_iff (σ : K ≃ₐ[F] K) (j : d.rootIndex) :
    (∀ k, transportedRoot d e k = ρsc σ⁻¹ (transportedRoot d e j) →
      ¬ d.toSplitPinning.base.IsPos k) ↔ ¬ m.gauge.pos (ρ σ⁻¹ (m.r j)) := by
  obtain ⟨i, hi⟩ := m.onto _ (m.gauge.roots.galois_mem σ⁻¹ _ (m.mem j))
  have ht : transportedRoot d e i = ρsc σ⁻¹ (transportedRoot d e j) := by
    rw [m.root, m.root, hi]
    exact (characterLattice.galoisRepresentation_precompose F K a.scToTorus σ⁻¹ (m.r j)).symm
  rw [← hi, m.pos]
  exact ⟨fun h => h i ht, fun h k hk => (transported_injective a d e (hk.trans ht.symm)).symm ▸ h⟩

variable {A A' : splitCharacters F K a.torus → Kˣ} {B B' : splitCharacters F K a.scTorus → Kˣ}

theorem part (h : ∀ x ∈ R, B (pull a K x) = A x) (σ : K ≃ₐ[F] K) :
    splittingTorusPart d B e σ = m.gauge.delta (fun x => cocharacterEval (m.y x) (A x)) σ := by
  let _ := Fintype.ofFinite d.rootIndex
  let f (j : d.rootIndex) := WeilGm.cocharacterValue F K a.scTorus
    (CommGroupScheme.groupHom (d.toSplitPinning.rootDatum.coroot j ≫ e.hom)) K
      (B (transportedRoot d e j))
  let S := ((R).filter m.gauge.pos).filter (fun x => ¬ m.gauge.pos (ρ σ⁻¹ x))
  calc
    _ = ∏ j ∈ Finset.univ.filter (fun j => m.r j ∈ S), f j := by
      unfold splittingTorusPart
      apply finprod_cond_eq_prod_of_cond_iff f
      intro j _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, m.mem, m.pos,
        m.negative_iff σ j]
    _ = ∏ x ∈ S, cocharacterEval (m.y x) (A x) := by
      refine Finset.prod_bij (fun j _ => m.r j) (fun _ h => (Finset.mem_filter.mp h).2)
        (fun _ _ _ _ h => m.inj h) ?_ ?_
      · intro x hx
        obtain ⟨j, rfl⟩ := m.onto x (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
      · intro j _
        unfold f
        rw [m.root, h _ (m.mem j), m.coroot, eval_eq]
    _ = _ := by simp only [S, Finset.prod_filter, ite_not, Gauge.delta]

def family (ha : IsADatum ρ R A) (ha' : IsADatum ρ R A') : Family ρ R a.scTorus where
  y := m.y
  b x := A' x / A x
  neg := m.neg
  even _ hx := ha.div_neg ha' hx
  galois := m.galois
  equiv σ _ hx := ha.div_galois ha' σ hx

set_option maxHeartbeats 500000 in
theorem part_change (ha : IsADatum ρ R A) (ha' : IsADatum ρ R A')
    (h : ∀ x ∈ R, B (pull a K x) = A x) (h' : ∀ x ∈ R, B' (pull a K x) = A' x)
    (σ : K ≃ₐ[F] K) :
    splittingTorusPart d B' e σ = ((m.family ha ha').z m.gauge).val σ *
      splittingTorusPart d B e σ := by
  rw [m.part h', m.part h]
  change _ = m.gauge.delta (m.family ha ha').point σ * _
  unfold Gauge.delta
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ => ?_
  split
  · simp
  · change cocharacterEval (m.y x) (A' x) = cocharacterEval (m.y x) (A' x / A x) * _
    rw [← cocharacterEval_mul, div_mul_cancel]

end Transport

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable [LocallyOfFiniteType a.cover.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [IsSepClosure F K]
  {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))

set_option maxHeartbeats 800000 in
theorem value (hsc : ScRootPullbackStatement.{u}) (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (hgal : IsGaloisRootPairing ρ (torusAction F K a.torus) P)
    (hs : ∀ i : I, sT (ofAdd (P.coroot i)) = 1 ↔ P.root i ∈ RH)
    {χ : splitCharacters F K a.torus → Kˣ → ℂˣ} (hχ : IsChiDatum ρ R χ)
    {A A' : splitCharacters F K a.torus → Kˣ} {v v' : ℂˣ}
    (hv : IsDeltaIValue F K a d A sT v) (hv' : IsDeltaIValue F K a d A' sT v') :
    IsDeltaIValue F K a d A' sT (v * aDataChangeFactor ρ R RH χ A A') := by
  obtain ⟨hd, ha, B, _, κ, hB, ⟨z, hz, ⟨t, e, he, hw⟩, rfl⟩, hκ, hv⟩ := hv
  obtain ⟨_, ha', B', _, _, hB', _⟩ := hv'
  obtain ⟨m⟩ := exists_transport a d e P hsc conjugatingIsoRoots hG hP hgal hs he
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
    have hp := pairing m.gauge D ho torusGaloisCocharacterRealization a.scPreimage_isTorus
      κ hdet hχ (a := A) (a' := A') (fun _ => rfl)
    obtain ⟨p, hp', _⟩ := (torusDuality F K a.scTorus a.scPreimage_isTorus).1.2.2.2
    apply (hp' κ _ _).mp
    rw [map_mul, (hp' κ _ _).mpr hv, (hp' κ _ _).mpr hp]

end Langlands.Endoscopy.TransferFactor.ADataChange
