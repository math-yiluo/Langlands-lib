import Langlands.Stabilization.Descent.NonstandardCoverIsogeny
import Langlands.Endoscopy.Nonstandard.TripleLeviProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof

/-! # The common rational coroot space of the derived covers -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Endoscopy.Nonstandard Endoscopy.Weighted
open DiagramIsogeny TripleLeviProof

namespace CoverIsogeny

private theorem compare_ranges {V W P : Type} [AddCommGroup V] [Module ℚ V]
    [AddCommGroup W] [Module ℚ W] [AddCommGroup P] [Module ℚ P]
    (f : V →ₗ[ℚ] P) (g : W →ₗ[ℚ] P) (hf : Function.Injective f)
    (hg : Function.Injective g) (h : LinearMap.range f = LinearMap.range g) :
    ∃ e : V ≃ₗ[ℚ] W, ∀ v, g (e v) = f v := by
  let a := LinearEquiv.ofInjective f hf
  let b := LinearEquiv.ofInjective g hg
  let i := LinearEquiv.ofEq _ _ h
  refine ⟨a.trans (i.trans b.symm), fun v => ?_⟩
  change g (b.symm (i (a v))) = _
  have eq := congrArg Subtype.val (b.apply_symm_apply (i (a v)))
  exact eq.trans (LinearEquiv.coe_ofEq_apply h (a v))

variable {F : Type} [Field F] {A B M N : Pinned F}
    (L : LeviTriple M N) (X : DiagramDerivedCover A M) (Y : DiagramDerivedCover B N)

theorem index_eq (i : B.datum.I) : X.index (index L X Y i) = L.τ (Y.index i) :=
  X.index.apply_symm_apply _

theorem simple (hX : Based X) (hY : Based Y) (i : B.datum.I) :
    i ∈ B.datum.simple ↔ index L X Y i ∈ A.datum.simple := by
  rw [hX, hY, index_eq, L.simple]

theorem injective : Function.Injective (X.e.baseChange ℚ) :=
  have := DiagramIsogeny.flat_rat
  Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ) X.e X.injective

theorem coroot (i : A.datum.I) :
    X.e.baseChange ℚ (ratMap A.datum.Y (A.datum.datum.coroot i)) =
      ratMap M.datum.Y (M.datum.datum.coroot (X.index i)) :=
  congrArg (ratMap M.datum.Y) (X.cover.coroots i)

theorem cartan (i j : A.datum.I) :
    M.datum.datum.pairing (X.index i) (X.index j) = A.datum.datum.pairing i j :=
  (congrArg (M.datum.datum.root' (X.index i)) (X.cover.coroots j).symm).trans
    (X.cover.roots i (A.datum.datum.coroot j))

private def left : A.datum.YQ →ₗ[ℚ] N.datum.YQ :=
  L.j.push.toLinearMap.comp (X.e.baseChange ℚ)

private theorem left_coroot (i : B.datum.I) :
    left L X (ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i))) =
      L.b (Y.index i) • Y.e.baseChange ℚ (ratMap B.datum.Y (B.datum.datum.coroot i)) := by
  simp only [left, LinearMap.comp_apply, LinearEquiv.coe_coe, coroot, index_eq, L.coroots]

private theorem ranges :
    LinearMap.range (left L X) = LinearMap.range (Y.e.baseChange ℚ) := by
  apply le_antisymm
  · rw [LinearMap.range_eq_map, ← X.semisimple.2, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, _, rfl⟩, rfl⟩
    obtain ⟨i, rfl⟩ := (index L X Y).surjective k
    refine ⟨L.b (Y.index i) • ratMap B.datum.Y (B.datum.datum.coroot i), ?_⟩
    rw [map_smul]
    exact (left_coroot L X Y i).symm
  · rw [LinearMap.range_eq_map, ← Y.semisimple.2, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, _, rfl⟩, rfl⟩
    refine ⟨(L.b (Y.index i))⁻¹ • ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i)), ?_⟩
    rw [map_smul, left_coroot, inv_smul_smul₀ (L.roots _).1.ne']
    rfl

private theorem push_exists :
    ∃ p : A.datum.YQ ≃ₗ[ℚ] B.datum.YQ, ∀ y, Y.e.baseChange ℚ (p y) = left L X y :=
  compare_ranges _ _ (L.j.push.injective.comp (injective X)) (injective Y) (ranges L X Y)

private def transpose (p : A.datum.YQ ≃ₗ[ℚ] B.datum.YQ) : B.datum.XQ ≃ₗ[ℚ] A.datum.XQ :=
  (pairingEquiv B.datum).trans (p.dualMap.trans (pairingEquiv A.datum).symm)

private theorem transpose_eq (p : A.datum.YQ ≃ₗ[ℚ] B.datum.YQ) (x : B.datum.XQ) (y : A.datum.YQ) :
    A.datum.pairing (transpose (A := A) (B := B) p x) y = B.datum.pairing x (p y) := by
  have h : pairingEquiv A.datum (transpose (A := A) (B := B) p x) =
      p.dualMap (pairingEquiv B.datum x) := (pairingEquiv A.datum).apply_symm_apply _
  rw [pairingEquiv_apply] at h
  rw [h, LinearEquiv.dualMap_apply, pairingEquiv_apply]

private theorem compare_cartan (i j : B.datum.I) :
    L.b (Y.index i) * (A.datum.datum.pairing (index L X Y i) (index L X Y j) : ℚ) =
      L.b (Y.index j) * (B.datum.datum.pairing i j : ℚ) := by
  rw [← cartan X, ← cartan Y, index_eq, index_eq]
  have e := L.j.transpose (ratMap N.datum.X (N.datum.datum.root (Y.index i)))
    (ratMap M.datum.Y (M.datum.datum.coroot (L.τ (Y.index j))))
  rw [(L.roots _).2, L.coroots, map_smul, LinearMap.smul_apply, map_smul,
    pairing_ratMap, pairing_ratMap, smul_eq_mul, smul_eq_mul] at e
  exact e

private theorem root (p : A.datum.YQ ≃ₗ[ℚ] B.datum.YQ)
    (hc : ∀ i, p (ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i))) =
      L.b (Y.index i) • ratMap B.datum.Y (B.datum.datum.coroot i)) (i : B.datum.I) :
    transpose (A := A) (B := B) p (ratMap B.datum.X (B.datum.datum.root i)) =
      L.b (Y.index i) • ratMap A.datum.X (A.datum.datum.root (index L X Y i)) := by
  apply pairing_injective A.datum
  refine LinearMap.ext_on X.semisimple.2 ?_
  rintro _ ⟨k, _, rfl⟩
  obtain ⟨j, rfl⟩ := (index L X Y).surjective k
  simp only [Function.comp_apply, transpose_eq, hc, map_smul, LinearMap.smul_apply,
    pairing_ratMap, smul_eq_mul]
  exact (compare_cartan L X Y i j).symm

theorem unique {j k : Isogeny A.datum B.datum} (h : Commutes L X Y j)
    (h' : Commutes L X Y k) : j = k := by
  have hp : j.push = k.push :=
    LinearEquiv.ext fun y => injective Y ((h y).trans (h' y).symm)
  have hq : j.pull = k.pull := by
    apply LinearEquiv.ext
    intro x
    apply pairing_injective A.datum
    apply LinearMap.ext
    intro y
    rw [j.transpose, k.transpose, hp]
  cases j
  cases k
  congr

theorem lift (hX : Based X) (hY : Based Y) :
    ∃ j : Isogeny A.datum B.datum, Commutes L X Y j ∧
      (∀ i, j.push (ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i))) =
        L.b (Y.index i) • ratMap B.datum.Y (B.datum.datum.coroot i)) ∧
      (∀ i, j.pull (ratMap B.datum.X (B.datum.datum.root i)) =
        L.b (Y.index i) • ratMap A.datum.X (A.datum.datum.root (index L X Y i))) := by
  obtain ⟨p, hp⟩ := push_exists L X Y
  have hc (i) : p (ratMap A.datum.Y (A.datum.datum.coroot (index L X Y i))) =
      L.b (Y.index i) • ratMap B.datum.Y (B.datum.datum.coroot i) := by
    apply injective Y
    rw [hp, left_coroot, map_smul]
  have hc' (k) : p (ratMap A.datum.Y (A.datum.datum.coroot k)) =
      L.b (Y.index ((index L X Y).symm k)) •
        ratMap B.datum.Y (B.datum.datum.coroot ((index L X Y).symm k)) := by
    simpa only [Equiv.apply_symm_apply] using hc ((index L X Y).symm k)
  have hr := root L X Y p hc
  let j : Isogeny A.datum B.datum := {
    pull := transpose (A := A) (B := B) p
    push := p
    transpose := transpose_eq (A := A) (B := B) p
    roots := carriesLines_of_scale _ _ _ (index L X Y) (fun i => L.b (Y.index i))
      (fun _ => (L.roots _).1.ne') hr _ _ (fun _ => by simp)
    simpleRoots := carriesLines_of_scale _ _ _ (index L X Y) (fun i => L.b (Y.index i))
      (fun _ => (L.roots _).1.ne') hr _ _ (simple L X Y hX hY)
    coroots := carriesLines_of_scale _ _ _ (index L X Y).symm
      (fun i => L.b (Y.index ((index L X Y).symm i))) (fun _ => (L.roots _).1.ne') hc' _ _
      (fun _ => by simp)
    simpleCoroots := carriesLines_of_scale _ _ _ (index L X Y).symm
      (fun i => L.b (Y.index ((index L X Y).symm i))) (fun _ => (L.roots _).1.ne') hc' _ _
      (fun i => by rw [simple L X Y hX hY, Equiv.apply_symm_apply]) }
  exact ⟨j, hp, hc, hr⟩

end CoverIsogeny

theorem nonstandardCoverIsogeny : NonstandardCoverIsogenyStatement := by
  intro F _ A B M N L X Y hX hY
  obtain ⟨j, hj, hc, hr⟩ := CoverIsogeny.lift L X Y hX hY
  exact ⟨j, hj, hc, hr, fun _ h => CoverIsogeny.unique L X Y h hj⟩

end Langlands.Stabilization.Descent.Nonstandard
