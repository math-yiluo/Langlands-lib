import Langlands.Endoscopy.Data.SL2RootCriterion
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Reductive.RootDatumWeylLift

/-! # Admissibility of maximal torus isomorphisms in rank one -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

theorem rankOne_sign {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (c : X ≃+ ℤ) (a b : X ≃+ Y) :
    (∀ x, a x = b x) ∨ (∀ x, a x = -b x) := by
  let u := (c.symm.trans a).trans (b.symm.trans c)
  have hu (n : ℤ) : u n = n * u 1 := by
    simpa only [zsmul_eq_mul, Int.cast_id, mul_one] using map_zsmul u n (1 : ℤ)
  have h := hu (u.symm 1)
  rw [AddEquiv.apply_symm_apply, mul_comm] at h
  have he (x : X) : (b.symm.trans c) (a x) = c x * u 1 := by
    simpa only [u, AddEquiv.trans_apply, AddEquiv.symm_apply_apply] using hu (c x)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h.symm with h₁ | h₁
  · left
    intro x
    apply (b.symm.trans c).injective
    rw [he, h₁, mul_one, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]
  · right
    intro x
    apply (b.symm.trans c).injective
    rw [he, h₁, mul_neg_one, map_neg, AddEquiv.trans_apply, AddEquiv.symm_apply_apply]

private theorem exists_negating_coreflection {X Y J : Type*} [Finite J]
    [AddCommGroup X] [AddCommGroup Y] (P : RootDatum J X Y) [P.IsReduced]
    (c : Y ≃+ ℤ) (hs : P.corootSpan ℤ = ⊤) :
    ∃ j : J, ∀ y : Y, P.coreflection j y = -y := by
  have hne : Nonempty J := by
    by_contra! he
    have hbot : P.corootSpan ℤ ≤ ⊥ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact (he.false j).elim
    have hz : c.symm 1 = 0 := hbot (by rw [hs]; trivial)
    exact one_ne_zero (by simpa using congrArg c hz : (1 : ℤ) = 0)
  obtain ⟨j⟩ := hne
  refine ⟨j, fun y => ?_⟩
  obtain ⟨m, rfl⟩ := SL2EllipticTorus.coroot_generates_of_rankOne P c hs j y
  rw [map_zsmul, RootPairing.coreflection_apply_self, smul_neg]

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
  {T TH : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "C" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "TG" => dG.toSplitPinning.torus
local notation "TH₀" => dH.toSplitPinning.torus

/-- The lattice isomorphism from the pinned torus of `H` to that of `G`
obtained by expressing `f` in the two chosen conjugation coordinates. -/
def pinnedTorusComparison (eH : TH₀ ≅ (B).obj TH) (f : TH ≅ T) (e : TG ≅ (B).obj T) :
    cocharacterLattice TH₀ ≃+ cocharacterLattice TG :=
  cocharacterLattice.congr (eH ≪≫ (B).mapIso f ≪≫ e.symm)

theorem isConjugatingIso_of_inner (i : T.toGrp ⟶ G)
    (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((C).obj G).X)
    (e : TG ≅ (B).obj T)
    (hg : dG.toSplitPinning.inclusion ≫ (((C).obj G).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫ (C).map i) :
    IsConjugatingIso dG i (basePoints F K G g) e := by
  intro t
  rw [← hg]
  change basePoints F K G (t ≫ dG.toSplitPinning.inclusion.hom.hom ≫
    (((C).obj G).innerIso g).hom.hom.hom) = _
  rw [← Category.assoc, comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv]

variable [CharZero F] [IsSepClosure F K]

theorem exists_inner_torus_iso [Smooth G.X.hom] (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) :
    ∃ (g : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((C).obj G).X)
      (e : TG ≅ (B).obj T),
      dG.toSplitPinning.inclusion ≫ (((C).obj G).innerIso g).hom =
        CommGroupScheme.groupHom e.hom ≫ (C).map i := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have := dG.isConnectedReductive.smooth
  have := dG.isConnectedReductive.isAffineHom
  have := dG.isConnectedReductive.connectedSpace
  exact maximalTorusConjugacy K ((C).obj G) (TG) ((B).obj T)
    dG.toSplitPinning.inclusion ((C).map i) dG.isMaximalTorus
    ((maximalTorusBaseChange F K G T i hi.1 hi.2.1).1 hi)

omit [CharZero F] [IsSepClosure F K] in
theorem exists_inverting_normalizer (hG : IsSimplyConnected G)
    (c : cocharacterLattice TG ≃+ ℤ) :
    ∃ (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ ((C).obj G).X) (σ : TG ≅ TG),
      IsNormalizingPoint dG.toSplitPinning.inclusion n σ ∧
        ∀ y : cocharacterLattice TG, y ≫ σ.hom = -y := by
  let P := dG.rootDatum
  have : P.IsReduced := dG.isReduced
  have := dG.isConnectedReductive.isAffineHom
  have hs : P.corootSpan ℤ = ⊤ := splitSimplyConnectedCorootSpanIndependent K ((C).obj G)
    (isSimplyConnectedFieldExtension F K _ hG) (TG) dG.isSplitTorus dG.toSplitPinning.inclusion
    dG.isMaximalTorus dG.rootIndex P dG.isRootDatum dG.isReduced
  obtain ⟨j, hj⟩ := exists_negating_coreflection P c hs
  obtain ⟨n, σ, hn, hσ⟩ := dG.isRootDatum.2.2 j
  refine ⟨n, σ, hn, fun y => ?_⟩
  rw [comp_hom_eq_coreflection_of_characterAut dG.isRootDatum.1 hσ]
  exact hj y

omit [CharZero F] [IsSepClosure F K] in
theorem pinnedTorusComparison_comp (eH : TH₀ ≅ (B).obj TH) (f : TH ≅ T) (e : TG ≅ (B).obj T)
    (y : cocharacterLattice TH₀) :
    pinnedTorusComparison dG dH eH f e y ≫ e.hom =
      y ≫ eH.hom ≫ (B).map f.hom := by
  change (y ≫ eH.hom ≫ (B).map f.hom ≫ e.inv) ≫ e.hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In simply connected rank one, either orientation of a lattice
identification can be realized by conjugation. The conjugating data on
the `H` side are fixed throughout. -/
theorem exists_rankOne_conjugatingIso [Smooth G.X.hom] (hG : IsSimplyConnected G)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (eH : TH₀ ≅ (B).obj TH) (f : TH ≅ T)
    (c : cocharacterLattice TH₀ ≃+ ℤ)
    (ℓ : cocharacterLattice TH₀ ≃+ cocharacterLattice TG) :
    ∃ (g : affinePoints G (CommAlgCat.of F K)) (e : TG ≅ (B).obj T),
      IsConjugatingIso dG i g e ∧ ∀ y : cocharacterLattice TH₀,
        y ≫ eH.hom ≫ (B).map f.hom = ℓ y ≫ e.hom := by
  obtain ⟨g, e, hg⟩ := exists_inner_torus_iso dG i hi
  rcases rankOne_sign c (pinnedTorusComparison dG dH eH f e) ℓ with h | h
  · refine ⟨_, e, isConjugatingIso_of_inner dG i g e hg, fun y => ?_⟩
    rw [← pinnedTorusComparison_comp dG dH eH f e y, h]
  obtain ⟨n, σ, hn, hσ⟩ := exists_inverting_normalizer dG hG (ℓ.symm.trans c)
  refine ⟨_, σ ≪≫ e, isConjugatingIso_of_inner dG i (g * n) (σ ≪≫ e) ?_, fun y => ?_⟩
  · unfold IsNormalizingPoint at hn
    rw [innerIso_mul_hom, ← Category.assoc, hn, Category.assoc, hg, ← Category.assoc]
    rfl
  · rw [← pinnedTorusComparison_comp dG dH eH f e y, h, Iso.trans_hom,
      ← Category.assoc, hσ]

theorem isAdmissibleEmbedding_of_rankOne [Smooth G.X.hom] [Smooth H.X.hom]
    (hG : IsSimplyConnected G) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i)
    (iH : TH.toGrp ⟶ H) (hiH : IsMaximalTorus iH) (f : TH ≅ T)
    (c : cocharacterLattice TH₀ ≃+ ℤ)
    (ℓ : cocharacterLattice TH₀ ≃+ cocharacterLattice TG) :
    IsAdmissibleEmbedding dG dH ℓ.toAddMonoidHom i iH f.hom := by
  obtain ⟨gH, eH, hgH⟩ := exists_inner_torus_iso dH iH hiH
  obtain ⟨g, e, hg, he⟩ := exists_rankOne_conjugatingIso dG dH hG i hi eH f c ℓ
  exact ⟨g, e, _, eH, hg, isConjugatingIso_of_inner dH iH gH eH hgH, he⟩

end Langlands.Endoscopy.Data
