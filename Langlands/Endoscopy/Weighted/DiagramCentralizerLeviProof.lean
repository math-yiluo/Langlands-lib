import Langlands.Endoscopy.Weighted.DiagramCentralizerLevi
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof

/-! # The two standard faces of the ambient cover -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open DiagramForwardShiftRestrictionProof (face_root toCenter center_star)
open DiagramForwardEllipticLeviProof (conj_mem conj)
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace DiagramCentralizerLeviProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g v p n : DiagramPinned F K} {L : DiagramLieData m a h b g}
  (A : DiagramLeviPosition L v)

local notation "β" => algebraBaseMap F K
local notation "B" => GroupScheme.baseChange β

theorem cover_root (i : v.datum.I) (x : v.datum.Y) :
    g.datum.datum.root' (A.index i) (L.C.e (A.e.symm x)) = v.datum.datum.root' i x :=
  A.cover.roots i x

theorem dominant (i : g.datum.I) (hi : i ∈ g.datum.simple) :
    0 ≤ g.datum.datum.root' i (L.C.e (A.e.symm A.ν)) := by
  obtain ⟨j, rfl⟩ := A.index.surjective i
  rw [cover_root]
  exact A.dominant j ((A.based j).mpr hi)

theorem fixed (σ : K ≃ₐ[F] K) :
    (pinningStar g.pin σ).val.coweightEquiv (L.C.e (A.e.symm A.ν)) = L.C.e (A.e.symm A.ν) := by
  symm
  rw [← LinearEquiv.symm_apply_eq]
  have he : (pinningStar v.pin σ).val.coweightEquiv.symm A.ν = A.ν := by
    rw [LinearEquiv.symm_apply_eq, A.fixed]
  have h := A.cover.star σ A.ν
  rw [he] at h
  exact h.symm

variable (P : DiagramStandardFace v p A.ν) (N : DiagramStandardFace g n (L.C.e (A.e.symm A.ν)))

/-- The given cocharacters on the two faces agree under the cover. -/
theorem cochar :
    (CommGroupScheme.groupHom P.cochar ≫ v.pin.inclusion) ≫ A.π =
      CommGroupScheme.groupHom N.cochar ≫ g.pin.inclusion := by
  let := GaloisCocharacterDescent.faithful_algebraPullback F K
  apply (B).map_injective
  apply (cancel_epi (Gm.baseChangeIso β).inv).mp
  rw [Category.assoc, Functor.map_comp, Functor.map_comp, Functor.map_comp, ← Category.assoc,
    ← cocharacterLattice.groupHom_baseChange, ← Category.assoc (Gm.baseChangeIso β).inv,
    ← cocharacterLattice.groupHom_baseChange, P.lift, N.lift]
  exact A.cover.torus _

/-- The endoscopic roots lift to roots of the upper face. -/
theorem upper_indices : ∃ j : h.datum.I ↪ p.datum.I, ∀ i,
    P.index (j (L.C.secondIndex (L.P.matchRoot i))) = A.index.symm (L.C.barredIndex i) := by
  have hm (i : a.datum.I) : A.index.symm (L.C.barredIndex i) ∈ Set.range P.index := by
    rw [P.image, Set.mem_ofPred_eq, ← cover_root A, Equiv.apply_symm_apply, A.face]
  choose t ht using hm
  have hi : Function.Injective t := by
    intro x y hxy
    apply L.P.matchRoot.injective
    apply L.C.secondIndex.injective
    apply h.datum.datum.root.injective
    rw [← A.root, ← A.root, ← ht, ← ht, hxy]
  refine ⟨L.C.secondIndex.symm.toEmbedding.trans
    (L.P.matchRoot.symm.toEmbedding.trans ⟨t, hi⟩), fun i => ?_⟩
  change P.index (t (L.P.matchRoot.symm (L.C.secondIndex.symm
    (L.C.secondIndex (L.P.matchRoot i))))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, ht]

theorem upper_coroot (i : a.datum.I) :
    A.e (L.C.h (h.datum.datum.coroot (L.C.secondIndex (L.P.matchRoot i)))) =
      v.datum.datum.coroot (A.index.symm (L.C.barredIndex i)) := by
  have he : Function.Injective L.C.e := fun x y h => L.T.inj_f (by rw [← L.C.lift, ← L.C.lift, h])
  apply A.e.symm.injective
  apply he
  rw [LinearEquiv.symm_apply_apply, A.coroot]
  have h := A.cover.coroots (A.index.symm (L.C.barredIndex i))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

/-- Restriction of the pinned torus identification to the upper face. -/
theorem upper : ∃ I : DiagramInnerData L p,
    (∀ y, P.push (I.inner y) = A.e y) ∧
    (∀ χ, I.pull (P.pull χ) = diagramAmbientPull L v A.e χ) ∧
    (∀ j, I.ambient j = A.index (P.index j)) ∧
    (∀ i, I.ambient (I.index (L.C.secondIndex (L.P.matchRoot i))) = L.C.barredIndex i) := by
  obtain ⟨j, hj⟩ := upper_indices A P
  let I : DiagramInnerData L p :=
    { inner := A.e.trans P.push.symm
      pull := P.pull.symm.trans (diagramAmbientPull L v A.e)
      pairing := by
        intro χ y
        obtain ⟨x, rfl⟩ := P.pull.surjective χ
        simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
          diagramAmbientPull_pair, P.pairing, LinearEquiv.apply_symm_apply]
      index := j
      roots := by
        intro i
        obtain ⟨u, rfl⟩ := L.C.secondIndex.surjective i
        obtain ⟨k, rfl⟩ := L.P.matchRoot.surjective u
        rw [LinearEquiv.trans_apply, ← P.roots, LinearEquiv.symm_apply_apply, hj, A.root]
      coroots := by
        intro i
        obtain ⟨u, rfl⟩ := L.C.secondIndex.surjective i
        obtain ⟨k, rfl⟩ := L.P.matchRoot.surjective u
        apply P.push.injective
        rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, P.coroots, hj, upper_coroot]
      ambient := P.index.trans A.index.toEmbedding
      ambientRoot := by
        intro i y
        rw [face_root P, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
          ← cover_root A, LinearEquiv.symm_apply_apply]
        rfl
      star := by
        intro σ
        obtain ⟨c, hc, hσ⟩ := A.star σ
        rw [← P.image] at hc
        have hw := conj_mem P hc
        rw [leviWeyl_univ] at hw
        obtain ⟨w, hw⟩ := hw
        refine ⟨w, fun χ => ?_⟩
        obtain ⟨x, rfl⟩ := P.pull.surjective χ
        have hw' (z) : w.val.weightEquiv (P.pull z) = P.pull (c z) := by
          simpa [conj] using congrArg (fun f => f (P.pull z)) hw
        change diagramAmbientPull L v A.e (P.pull.symm (w.val.weightEquiv
          ((pinningStar p.pin σ).val.weightEquiv (P.pull x)))) =
            (pinningStar h.pin σ).val.weightEquiv
              (diagramAmbientPull L v A.e (P.pull.symm (P.pull x)))
        rw [← P.star, hw', LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
        exact hσ x }
  refine ⟨I, fun _ => P.push.apply_symm_apply _, fun χ => ?_, fun _ => rfl, fun i => ?_⟩
  · exact congrArg (diagramAmbientPull L v A.e) (P.pull.symm_apply_apply χ)
  · change A.index (P.index (j _)) = _
    rw [hj, Equiv.apply_symm_apply]

theorem indices : ∃ j : p.datum.I ≃ n.datum.I,
    ∀ i, N.index (j i) = A.index (P.index i) := by
  have him (i : v.datum.I) : A.index i ∈ Set.range N.index ↔ i ∈ Set.range P.index := by
    rw [N.image, P.image, Set.mem_ofPred_eq, Set.mem_ofPred_eq, cover_root]
  have ht (i : p.datum.I) := (him (P.index i)).mpr ⟨i, rfl⟩
  choose j hj using ht
  have hi : Function.Injective j := by
    intro x y hxy
    apply P.index.injective
    apply A.index.injective
    rw [← hj, ← hj, hxy]
  have hs : Function.Surjective j := by
    intro y
    obtain ⟨i, hi⟩ := A.index.surjective (N.index y)
    obtain ⟨x, rfl⟩ := (him i).mp ⟨y, hi.symm⟩
    exact ⟨x, N.index.injective ((hj x).trans hi)⟩
  exact ⟨Equiv.ofBijective j ⟨hi, hs⟩, hj⟩

variable (I : DiagramInnerData L p) (hi : ∀ y, P.push (I.inner y) = A.e y)

include hi in
theorem lattice (y : p.datum.Y) : A.e.symm (P.push y) = I.inner.symm y := by
  obtain ⟨x, rfl⟩ := I.inner.surjective y
  rw [hi, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

include hi in
theorem torus (f : p.group ⟶ n.group) (hf : P.incl ≫ A.π = f ≫ N.incl) :
    IsLeviTorusMap (p := p) (n := n) f
      (N.push.symm.toLinearMap.comp (L.C.e.comp I.inner.symm.toLinearMap)) := by
  intro y
  apply (N.centralizer.baseChange β).hom_ext
  have he : CommGroupScheme.groupHom y ≫ p.pin.toSplitPinning.inclusion ≫ (B).map P.incl =
      CommGroupScheme.groupHom (P.push y) ≫ v.pin.toSplitPinning.inclusion := P.torus y
  have ht : CommGroupScheme.groupHom (P.push y) ≫ v.pin.toSplitPinning.inclusion ≫ (B).map A.π =
      CommGroupScheme.groupHom (L.C.e (A.e.symm (P.push y))) ≫ g.pin.toSplitPinning.inclusion :=
    A.cover.torus _
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← hf, Functor.map_comp,
    ← Category.assoc p.pin.toSplitPinning.inclusion, ← Category.assoc, he, Category.assoc,
    ht, lattice A P I hi]
  have hx := N.torus (N.push.symm (L.C.e (I.inner.symm y)))
  change _ = CommGroupScheme.groupHom (N.push (N.push.symm (L.C.e (I.inner.symm y)))) ≫
    g.pin.toSplitPinning.inclusion at hx
  rw [LinearEquiv.apply_symm_apply] at hx
  exact hx.symm

include hi in
theorem lower (ha : ∀ j, I.ambient j = A.index (P.index j)) :
    ∃ S : DiagramShiftData I n, S.Based ∧ P.incl ≫ A.π = S.f ≫ N.incl ∧
      SubgroupFunctor.range P.incl = (SubgroupFunctor.range N.incl).comap A.π ∧
      (∀ y, N.push (S.inner y) = y) ∧ (∀ j, N.index (S.index j) = I.ambient j) := by
  obtain ⟨hr, f, ⟨hf, hc⟩, -⟩ := A.restrict P N (cochar A P N)
  obtain ⟨j, hj⟩ := indices A P N
  let S : DiagramShiftData I n :=
    { f := f
      cover := hc
      inner := N.push.symm
      torus := torus A P N I hi f hf
      index := j
      roots := by
        intro i y
        rw [face_root N, LinearEquiv.apply_symm_apply, hj, ha]
      center := toCenter N
      central := fun _ => rfl
      star := center_star N }
  refine ⟨S, ⟨?_, ?_⟩, hf, hr, fun _ => N.push.apply_symm_apply _, fun k => (hj k).trans (ha k).symm⟩
  · intro i
    change i ∈ p.datum.simple ↔ j i ∈ n.datum.simple
    rw [P.simple, N.simple, hj, A.based]
  · intro i
    apply N.push.injective
    change N.push (N.push.symm (L.C.e (I.inner.symm (p.datum.datum.coroot i)))) =
      N.push (n.datum.datum.coroot (j i))
    rw [LinearEquiv.apply_symm_apply, N.coroots, hj, ← lattice A P I hi, P.coroots]
    exact A.cover.coroots _

end DiagramCentralizerLeviProof

open DiagramCentralizerLeviProof in
theorem diagramCentralizerLevi : DiagramCentralizerLeviStatement := by
  intro F K _ _ _ _ _ m a h b g v L A hv hg
  obtain ⟨p, ⟨P⟩⟩ := diagramStandardLevi v A.ν hv A.dominant A.fixed
  obtain ⟨n, ⟨N⟩⟩ := diagramStandardLevi g _ hg (dominant A) (fixed A)
  obtain ⟨I, hi, hp, ha, hb⟩ := upper A P
  obtain ⟨S, hs, hf, hr, hy, hj⟩ := lower A P N I hi ha
  exact ⟨p, n, P, N, I, S, hs, hf, hr, hi, hp, ha, hb, hy, hj⟩

end Langlands.Endoscopy.Weighted
