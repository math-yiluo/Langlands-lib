import Langlands.Endoscopy.TransferFactor.ADataChangeOrbits
import Langlands.Endoscopy.TransferFactor.ConjugatingIsoRoots
import Langlands.Endoscopy.TransferFactor.ScRootPullback
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # Transport from the pinned torus of the simply connected cover -/

noncomputable section

open Classical CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.ADataChange

open LocalDuality AlgebraicFundamentalGroup

set_option backward.isDefEq.respectTransparency false

universe u

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (a : Choice F G) [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom]
  (d : GaloisPinningData F K a.cover)
  (e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.scTorus)

local notation "X" => splitCharacters F K a.torus
local notation "R" => rootFinset K a.inclusion
local notation "ρ" => characterLattice.galoisRepresentation F K a.torus

abbrev pull (K : Type u) [Field K] [Algebra F K] :=
  characterLattice.precompose ((CommGroupScheme.baseChange (algebraBaseMap F K)).map a.scToTorus)

/-- A simultaneous parametrization of the roots of the maximal torus and
the pinned roots of the cover, with the lifted coroot attached to each root. -/
structure Transport (sT : Multiplicative (a.lattice K) →* ℂˣ) (RH : Finset X) where
  r : d.rootIndex → X
  inj : Function.Injective r
  mem : ∀ j, r j ∈ R
  onto : ∀ x ∈ R, ∃ j, r j = x
  root : ∀ j, transportedRoot d e j = pull a K (r j)
  gauge : Gauge ρ R
  pos : ∀ j, gauge.pos (r j) ↔ d.toSplitPinning.base.IsPos j
  y : X → a.scLattice K
  coroot : ∀ j, y (r j) = d.toSplitPinning.rootDatum.coroot j ≫ e.hom
  neg : ∀ x ∈ R, y (-x) = -y x
  galois : ∀ σ, ∀ x ∈ R, y (ρ σ x) = torusAction F K a.scTorus σ (y x)
  detect : ∀ x ∈ R, sT (ofAdd (a.corootMap K (y x))) = 1 ↔ x ∈ RH

omit [IsAffineHom G.X.hom] [IsAffineHom a.cover.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
theorem open_kernel :
    IsOpen ((ρ).asGroupHom.ker : Set (K ≃ₐ[F] K)) := by
  obtain ⟨M, hM, hfix⟩ := torusLatticeGaloisContinuity F K a.torus
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1)
  refine Subgroup.isOpen_mono ?_ M.fixingSubgroup_isOpen
  intro σ hσ
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  exact (hfix σ ((M.mem_fixingSubgroup_iff σ).mp hσ)).1

omit [IsSepClosure F K] [IsAffineHom G.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
theorem transported_injective : Function.Injective (transportedRoot d e) := by
  intro j k h
  apply d.toSplitPinning.rootDatum.root.injective
  exact (cancel_epi e.inv).mp h

omit [IsSepClosure F K] [IsAffineHom G.X.hom] [LocallyOfFiniteType a.cover.X.hom] in
theorem transported_neg (j : d.rootIndex) :
    transportedRoot d e (d.toSplitPinning.rootDatum.reflectionPerm j j) =
      -transportedRoot d e j := by
  change characterLattice.precompose e.inv
    (d.toSplitPinning.rootDatum.root (d.toSplitPinning.rootDatum.reflectionPerm j j)) = _
  exact (congrArg (characterLattice.precompose e.inv)
    (d.toSplitPinning.rootDatum.root_eq_neg_iff.mpr rfl)).trans
    (map_neg _ (d.toSplitPinning.rootDatum.root j))

variable {sT : Multiplicative (a.lattice K) →* ℂˣ} {RH : Finset (splitCharacters F K a.torus)}
  {I : Type u} [Finite I] (P : RootDatum I (splitCharacters F K a.torus) (a.lattice K))

omit [LocallyOfFiniteType a.cover.X.hom] [Finite I] in
private theorem transport_of_bijection (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (hgal : IsGaloisRootPairing ρ (torusAction F K a.torus) P)
    (hs : ∀ i : I, sT (ofAdd (P.coroot i)) = 1 ↔ P.root i ∈ RH)
    (u : d.rootIndex ≃ I)
    (hr : ∀ j, transportedRoot d e j = pull a K (P.root (u j)))
    (hy : ∀ j : d.rootIndex, a.corootMap K (d.toSplitPinning.rootDatum.coroot j ≫ e.hom) = P.coroot (u j)) :
    Nonempty (Transport a d e sT RH) := by
  let r (j : d.rootIndex) := P.root (u j)
  have hinj : Function.Injective r := P.root.injective.comp u.injective
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1
  have hfin := roots_baseChange_finite hG a.inclusion hsplit
  have hroots := rootFinset_isGaloisRootSet hG a.isMaximal hsplit
  have hRange : Set.range P.root = rootSet K a.inclusion := hP.2.1
  have hm (j : d.rootIndex) : r j ∈ R := by
    apply (mem_rootFinset hfin).mpr
    rw [← hRange]
    exact ⟨u j, rfl⟩
  have ht (x : X) (hx : x ∈ R) : ∃ j, r j = x := by
    have hx' : x ∈ Set.range P.root := hRange.symm ▸ (mem_rootFinset hfin).mp hx
    obtain ⟨i, rfl⟩ := hx'
    exact ⟨u.symm i, by simp [r]⟩
  have hn (j : d.rootIndex) :
      r (d.toSplitPinning.rootDatum.reflectionPerm j j) = -r j := by
    obtain ⟨k, hk⟩ := ht _ (hroots.neg_mem _ (hm j))
    rw [← hk]
    apply congrArg r
    apply transported_injective a d e
    rw [transported_neg, hr, hr]
    change -pull a K (r j) = pull a K (r k)
    rw [hk, map_neg]
  let p := Function.extend r d.toSplitPinning.base.IsPos (fun _ => False)
  have hp (j : d.rootIndex) : p (r j) ↔ d.toSplitPinning.base.IsPos j :=
    Iff.of_eq (hinj.extend_apply _ _ _)
  let g : Gauge ρ R :=
    { roots := hroots
      pos := p
      flip := by
        intro x hx
        obtain ⟨j, rfl⟩ := ht x hx
        rw [← hn, hp, hp]
        exact RootPairing.Base.IsPos.neg_iff_not _ _ }
  let y := Function.extend r (fun j => d.toSplitPinning.rootDatum.coroot j ≫ e.hom)
    (fun _ => (0 : a.scLattice K))
  have hc (j : d.rootIndex) : y (r j) = d.toSplitPinning.rootDatum.coroot j ≫ e.hom :=
    hinj.extend_apply _ _ _
  have hc' (i : I) : a.corootMap K (y (P.root i)) = P.coroot i := by
    obtain ⟨j, rfl⟩ := u.surjective i
    exact (congrArg (a.corootMap K) (hc j)).trans (hy j)
  refine ⟨r, hinj, hm, ht, hr, g, hp, y, hc, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, rfl⟩ := ht x hx
    apply a.corootMap_injective K
    rw [← hn, map_neg]
    unfold r
    rw [hc', hc']
    exact P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp (hn j))
  · intro σ x hx
    obtain ⟨j, rfl⟩ := ht x hx
    obtain ⟨i, hi, hi'⟩ := hgal.root σ (u j)
    apply a.corootMap_injective K
    unfold r
    rw [hi, hc', ← a.corootMap_galois, hc']
    exact hi'.symm
  · intro x hx
    obtain ⟨j, rfl⟩ := ht x hx
    unfold r
    rw [hc']
    exact hs _

theorem exists_transport (hsc : ScRootPullbackStatement.{u})
    (hconj : ConjugatingIsoRootsStatement.{u})
    (hG : IsConnectedReductive G)
    (hP : IsRootDatumOf (T := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
      ((GroupScheme.baseChange (algebraBaseMap F K)).map a.inclusion) P)
    (hgal : IsGaloisRootPairing ρ (torusAction F K a.torus) P)
    (hs : ∀ i : I, sT (ofAdd (P.coroot i)) = 1 ↔ P.root i ∈ RH)
    {h : affinePoints a.cover (CommAlgCat.of F K)} (he : IsConjugatingIso d a.scInclusion h e) :
    Nonempty (Transport a d e sT RH) := by
  have hC := a.isCover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : Smooth a.cover.X.hom := hC.smooth
  have hi := a.scInclusion_isMaximalTorus
  have hmax := (maximalTorusBaseChange F K a.cover a.scTorus a.scInclusion hi.1 hi.2.1).mp hi
  have hsplit := isSplitTorus_baseChange_of_isSepClosure (E := K) a.scTorus hi.1
  have hCK := hC.baseChange_fieldPoint (algebraBaseMap F K)
  obtain ⟨J, _, Q, hQ, _⟩ := rootDatumExistence K _ hCK _ hsplit _ hmax
  obtain ⟨v, hv⟩ := hsc F K G hG a I J P Q hP hQ
  obtain ⟨w, hw⟩ := hconj F K a.cover hC d a.scTorus a.scInclusion hi h e he J Q hQ
  apply transport_of_bijection a d e P hG hP hgal hs (w.trans v.symm)
  · intro j
    exact (hw j).1.trans (by
      rw [Equiv.trans_apply]
      exact (by simpa only [v.apply_symm_apply] using (hv (v.symm (w j))).1.symm))
  · intro j
    rw [(hw j).2, Equiv.trans_apply]
    simpa only [v.apply_symm_apply] using (hv (v.symm (w j))).2

end Langlands.Endoscopy.TransferFactor.ADataChange
