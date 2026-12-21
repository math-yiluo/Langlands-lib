import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLevi
import Langlands.Endoscopy.Weighted.DiagramDominantLeviProof
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.GroupScheme.Rational.TorusCentralizerQuasiSplit
import Langlands.GroupScheme.Reductive.SplitRankZeroIsomorphism
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof
import Langlands.GroupScheme.SplitExistence.ShortRoots
import Langlands.LinearAlgebra.RootDatumZeroFace

/-! # The elliptic Levi with the forward Weyl action: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality Nonstandard

namespace DiagramForwardEllipticLeviProof

section Lattice

variable {P : BasedDatum.{0,0,0}}

/-- The inverse of an automorphism on characters is transposed to the
inverse of its coweight map. -/
theorem pair_weight_symm (w : P.datum.Aut) (x : P.X) (z : P.Y) :
    P.datum.toLinearMap (w.weightEquiv.symm x) z =
      P.datum.toLinearMap x (w.coweightEquiv.symm z) := by
  have h := RootPairing.Equiv.toLinearMap_weightEquiv w (w.weightEquiv.symm x)
    (w.coweightEquiv.symm z)
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

/-- The inverse character action of an automorphism permutes the roots. -/
theorem weight_symm_root (w : P.datum.Aut) (k : P.I) :
    w.weightEquiv.symm (P.datum.root k) = P.datum.root (w.indexEquiv.symm k) := by
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.weightEquiv_apply,
    RootPairing.Hom.root_weightMap_apply]
  simp

/-- The inverse coweight map of an automorphism permutes the coroots. -/
theorem coweight_symm_coroot (w : P.datum.Aut) (k : P.I) :
    w.coweightEquiv.symm (P.datum.coroot k) = P.datum.coroot (w.indexEquiv k) := by
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]
  simp

end Lattice

section Face

variable {F K : Type} [Field F] [Field K] [Algebra F K] {p r : DiagramPinned F K}
  {ν : p.datum.Y} (face : DiagramStandardFace p r ν)

/-- The character comparison of a standard face intertwines the coroot pairings. -/
theorem coroot'_pull (j : r.datum.I) (x : p.datum.X) :
    r.datum.datum.coroot' j (face.pull x) = p.datum.datum.coroot' (face.index j) x := by
  change r.datum.datum.toLinearMap.flip _ _ = p.datum.datum.toLinearMap.flip _ _
  rw [LinearMap.flip_apply, LinearMap.flip_apply, face.pairing, face.coroots]

/-- The character comparison of a standard face intertwines the reflections in
corresponding roots. -/
theorem pull_reflection (j : r.datum.I) (x : p.datum.X) :
    face.pull (p.datum.datum.reflection (face.index j) x) =
      r.datum.datum.reflection j (face.pull x) := by
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul,
    face.roots, coroot'_pull]

/-- Conjugation of lattice automorphisms by the character comparison of the face. -/
def conj : (p.datum.X ≃ₗ[ℤ] p.datum.X) →* (r.datum.X ≃ₗ[ℤ] r.datum.X) where
  toFun v := face.pull.symm.trans (v.trans face.pull)
  map_one' := by ext; simp
  map_mul' u v := by ext; simp

/-- Conjugation carries the Weyl group of the face into the Weyl group of `r`. -/
theorem conj_mem {v : p.datum.X ≃ₗ[ℤ] p.datum.X}
    (hv : v ∈ leviWeyl p.datum (Set.range face.index)) :
    conj face v ∈ leviWeyl r.datum Set.univ := by
  have hle : leviWeyl p.datum (Set.range face.index) ≤
      (leviWeyl r.datum Set.univ).comap (conj face) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap]
    have hc : conj face (p.datum.datum.reflection (face.index j)) =
        r.datum.datum.reflection j := by
      ext χ
      change face.pull (p.datum.datum.reflection (face.index j) (face.pull.symm χ)) = _
      rw [pull_reflection, LinearEquiv.apply_symm_apply]
    rw [hc]
    exact Subgroup.subset_closure ⟨j, Set.mem_univ _, rfl⟩
  exact hle hv

end Face

end DiagramForwardEllipticLeviProof

open DiagramForwardEllipticLeviProof

/-- The root datum part of the elliptic Levi, from the rational standard Levi. -/
theorem diagramForwardEllipticFace_of (hStd : DiagramStandardLeviStatement)
    {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {m a h b g p : DiagramPinned F K} {L : DiagramLieData m a h b g}
    (I : DiagramInnerData L p) (hp : p.RationalChamber) :
    ∃ r : DiagramPinned F K, Nonempty (DiagramForwardEllipticFace I r) := by
  have hcor : ∀ i x, h.datum.datum.coroot' i (I.pull x) =
      p.datum.datum.coroot' (I.index i) x := by
    intro i x
    change h.datum.datum.toLinearMap.flip _ _ = p.datum.datum.toLinearMap.flip _ _
    rw [LinearMap.flip_apply, LinearMap.flip_apply, I.pairing, I.coroots]
  obtain ⟨w, μ, ν, -, -, -, hνd, hSν, hνf, -, hsub, hcorr, hU⟩ :=
    diagramDominantLevi p.datum h.datum (pinningStar p.pin) (pinningStar h.pin) I.pull I.index
      hcor I.star
  obtain ⟨r, ⟨face⟩⟩ := hStd p ν hp hνd hνf
  have hS : {i | ∀ x, I.pull (w.val.weightEquiv.symm x) ∈
      fixedDualCocharacters h.datum (pinningStar h.pin) Set.univ →
        p.datum.datum.coroot' i x = 0} = Set.range face.index :=
    hSν.trans face.image.symm
  have hU' : ∀ y, I.pull (w.val.weightEquiv.symm y) ∈
      fixedDualCocharacters h.datum (pinningStar h.pin) Set.univ ↔
        y ∈ fixedDualCocharacters p.datum (pinningStar p.pin) (Set.range face.index) := by
    intro y
    rw [← hS]
    exact Set.ext_iff.mp hU y
  have hidx : ∀ i, ∃ j, face.index j = w.val.indexEquiv (I.index i) := by
    intro i
    have hi : w.val.indexEquiv (I.index i) ∈ Set.range face.index := hS ▸ hsub i
    exact hi
  choose idx hidx using hidx
  have idx_inj : Function.Injective idx := by
    intro i i' hii
    have := congrArg face.index hii
    rw [hidx, hidx] at this
    exact I.index.injective (w.val.indexEquiv.injective this)
  let small : DiagramInnerData L r :=
    { inner := I.inner.trans (w.val.coweightEquiv.symm.trans face.push.symm)
      pull := face.pull.symm.trans (w.val.weightEquiv.symm.trans I.pull)
      pairing := by
        intro χ y
        obtain ⟨x, rfl⟩ := face.pull.surjective χ
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
        rw [I.pairing, face.pairing, LinearEquiv.apply_symm_apply, pair_weight_symm]
      index := ⟨idx, idx_inj⟩
      roots := by
        intro i
        change I.pull (w.val.weightEquiv.symm (face.pull.symm (r.datum.datum.root (idx i)))) = _
        rw [← face.roots, LinearEquiv.symm_apply_apply, hidx, weight_symm_root,
          Equiv.symm_apply_apply, I.roots]
      coroots := by
        intro i
        apply face.push.injective
        change face.push (face.push.symm (w.val.coweightEquiv.symm
          (I.inner (L.C.h (h.datum.datum.coroot i))))) = _
        rw [LinearEquiv.apply_symm_apply, I.coroots, face.coroots, coweight_symm_coroot]
        change _ = p.datum.datum.coroot (face.index (idx i))
        rw [hidx]
      ambient := face.index.trans (w.val.indexEquiv.symm.toEmbedding.trans I.ambient)
      ambientRoot := by
        intro j y
        change r.datum.datum.toLinearMap (r.datum.datum.root j)
          (face.push.symm (w.val.coweightEquiv.symm (I.inner y))) =
            g.datum.datum.root' (I.ambient (w.val.indexEquiv.symm (face.index j))) (L.C.e y)
        rw [← face.roots, face.pairing, LinearEquiv.apply_symm_apply, ← pair_weight_symm,
          weight_symm_root, ← I.ambientRoot]
      star := by
        intro σ
        obtain ⟨c, hc, hct⟩ := hcorr σ
        have hc' : c.val.weightEquiv ∈ leviWeyl p.datum (Set.range face.index) := by
          rw [← hS]
          exact hc
        have hmem := conj_mem face hc'
        rw [leviWeyl_univ] at hmem
        obtain ⟨w', hw'⟩ := hmem
        refine ⟨w', fun χ => ?_⟩
        obtain ⟨x, rfl⟩ := face.pull.surjective χ
        have hw'x : ∀ z, w'.val.weightEquiv (face.pull z) = face.pull (c.val.weightEquiv z) := by
          intro z
          have := congrArg (fun f => f (face.pull z)) hw'
          simpa [conj] using this
        change I.pull (w.val.weightEquiv.symm (face.pull.symm (w'.val.weightEquiv
          ((pinningStar r.pin σ).val.weightEquiv (face.pull x))))) =
            (pinningStar h.pin σ).val.weightEquiv
              (I.pull (w.val.weightEquiv.symm (face.pull.symm (face.pull x))))
        rw [← face.star, hw'x, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact hct x }
  have hinner : ∀ y, face.push (small.inner y) = w.val.coweightEquiv.symm (I.inner y) := by
    intro y
    change face.push (face.push.symm _) = _
    exact LinearEquiv.apply_symm_apply _ _
  have hpull : ∀ x, small.pull (face.pull x) = I.pull (w.val.weightEquiv.symm x) := by
    intro x
    change I.pull (w.val.weightEquiv.symm (face.pull.symm (face.pull x))) = _
    rw [LinearEquiv.symm_apply_apply]
  refine ⟨r, ⟨DiagramForwardEllipticFace.mk w ν hνd hνf face small hinner hpull hidx
    (fun _ => rfl) ?_ ?_⟩⟩
  · rw [← hS]
    ext i
    constructor
    · intro hi x hx
      exact hi _ hx
    · intro hi y hy
      have := hi (face.pull y) (by
        change I.pull (w.val.weightEquiv.symm (face.pull.symm (face.pull y))) ∈ _
        rwa [LinearEquiv.symm_apply_apply])
      rwa [LinearEquiv.symm_apply_apply] at this
  · ext x
    obtain ⟨y, rfl⟩ := face.pull.surjective x
    rw [Set.mem_preimage, hpull, hU']
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun σ => by rw [← face.star, h1 σ], fun j _ => ?_⟩
      rw [coroot'_pull]
      exact h2 _ ⟨j, rfl⟩
    · rintro ⟨h1, h2⟩
      refine ⟨fun σ => face.pull.injective (by rw [face.star, h1 σ]), ?_⟩
      rintro _ ⟨j, rfl⟩
      rw [← coroot'_pull]
      exact h2 j (Set.mem_univ _)

namespace DiagramForwardEllipticLeviProof

section Principal

variable {F K : Type} [Field F] [Field K] [Algebra F K] (r : DiagramPinned F K)

/-- The sum of the positive coroots of `r`. -/
def positiveCorootSum : r.datum.Y :=
  letI := Fintype.ofFinite r.datum.I
  ∑ a : r.datum.I, if 0 < r.datum.base.height a then r.datum.datum.coroot a else 0

/-- Every root pairs with the sum of the positive coroots to twice its height. -/
theorem root'_positiveCorootSum (i : r.datum.I) :
    r.datum.datum.root' i (positiveCorootSum r) = 2 * r.datum.base.height i := by
  classical
  let := Fintype.ofFinite r.datum.I
  have hpair (x : r.datum.X) : r.datum.datum.toLinearMap x (positiveCorootSum r) =
      GroupScheme.SplitExistence.posCorootSum r.datum.base x := by
    change r.datum.datum.toLinearMap x
      (∑ j : r.datum.I, if 0 < r.datum.base.height j then r.datum.datum.coroot j else 0) =
      ∑ j ∈ Finset.univ.filter r.datum.base.IsPos,
        r.datum.datum.toLinearMap x (r.datum.datum.coroot j)
    rw [map_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    simp only [RootPairing.Base.isPos_iff]
    split <;> simp
  obtain ⟨c, -, -, hc⟩ := r.datum.base.exists_root_eq_sum_int i
  change r.datum.datum.toLinearMap (r.datum.datum.root i) (positiveCorootSum r) = _
  rw [hpair, RootPairing.Base.height_eq_sum hc, hc, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [map_zsmul, GroupScheme.SplitExistence.posCorootSum_root r.datum.base hj, smul_eq_mul,
    mul_comm]

/-- The sum of the positive coroots is dominant. -/
theorem positiveCorootSum_dominant :
    ∀ i ∈ r.datum.simple, 0 ≤ r.datum.datum.root' i (positiveCorootSum r) := by
  intro i hi
  rw [root'_positiveCorootSum, r.datum.base.height_one_of_mem_support hi]
  norm_num

/-- An automorphism preserving the simple roots fixes the sum of the positive coroots. -/
theorem coweight_positiveCorootSum (θ : r.datum.datum.Aut)
    (hθ : ∀ a, a ∈ r.datum.base.support ↔ θ.indexEquiv a ∈ r.datum.base.support) :
    θ.coweightEquiv (positiveCorootSum r) = positiveCorootSum r := by
  classical
  let := Fintype.ofFinite r.datum.I
  unfold positiveCorootSum
  rw [map_sum]
  symm
  apply Fintype.sum_equiv θ.indexEquiv
  intro c
  have hi := LinearAlgebra.RootDatumZeroFace.isPos_indexEquiv_iff_of_based r.datum.base θ hθ c
  rw [RootPairing.Base.isPos_iff, RootPairing.Base.isPos_iff] at hi
  by_cases hpos : 0 < r.datum.base.height c
  · simp only [hpos, hi.mpr hpos, ↓reduceIte]
    rw [← coweight_symm_coroot θ c, LinearEquiv.apply_symm_apply]
  · have hneg : ¬ 0 < r.datum.base.height (θ.indexEquiv c) := fun h' => hpos (hi.mp h')
    simp only [hpos, hneg, ↓reduceIte, map_zero]

end Principal

end DiagramForwardEllipticLeviProof

/-- A pinned group whose Galois action preserves the chosen chamber is quasi-split. -/
theorem quasiSplit_of_rationalChamber (hStd : DiagramStandardLeviStatement)
    {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    (r : DiagramPinned F K) (hr : r.RationalChamber) : IsQuasiSplit r.group := by
  obtain ⟨s, ⟨face⟩⟩ := hStd r (positiveCorootSum r) hr (positiveCorootSum_dominant r)
    (fun σ => coweight_positiveCorootSum r _ (pinningStar r.pin σ).property)
  have hempty : IsEmpty s.pin.rootIndex := by
    refine ⟨fun j => ?_⟩
    have hj : face.index j ∈ {i | r.datum.datum.root' i (positiveCorootSum r) = 0} :=
      face.image ▸ ⟨j, rfl⟩
    rw [Set.mem_ofPred_eq, root'_positiveCorootSum] at hj
    exact r.datum.base.height_ne_zero (face.index j) (by omega)
  have hiso := IsConnectedReductive.isIso_of_roots_eq_empty s.pin.isConnectedReductive
    s.pin.isSplitTorus s.pin.isMaximalTorus
    ((s.pin.isRootDatum.2.1).symm.trans (Set.range_eq_empty _))
  have hsplit : IsSplitTorus ((GroupScheme.baseChange (algebraBaseMap F K)).obj s.group) :=
    IsSplitTorus.of_iso
      (@asIso _ _ _ _ _ hiso).symm
      s.pin.isSplitTorus
  have hZ : IsTorus s.group := ⟨K, inferInstance, inferInstance, hsplit⟩
  have hG : IsConnectedReductive r.group :=
    IsConnectedReductive.of_fieldExtension (K := K) r.pin.isConnectedReductive
  obtain ⟨A, a, ha, hrep⟩ := face.split
  exact IsSplitTorus.isQuasiSplit_of_torusCentralizer ha.1 hG a face.incl hrep hZ

/-- The centralizer of the connected fixed dual centre yields a quasi-split
rational Levi with an elliptic torus comparison. -/
theorem diagramForwardEllipticLevi : DiagramForwardEllipticLeviStatement := by
  intro F K _ _ _ _ _ m a h b g p L I hp
  obtain ⟨r, ⟨E⟩⟩ := diagramForwardEllipticFace_of diagramStandardLevi I hp
  exact ⟨r, quasiSplit_of_rationalChamber diagramStandardLevi r E.face.chamber, ⟨E⟩⟩

end Langlands.Endoscopy.Weighted
