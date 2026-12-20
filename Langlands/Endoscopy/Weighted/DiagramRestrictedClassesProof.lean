import Langlands.Endoscopy.Weighted.DiagramRestrictedClasses
import Langlands.Endoscopy.Weighted.DiagramLeviShiftProof
import Langlands.Endoscopy.Weighted.LeviLieClassesProof
import Langlands.Endoscopy.Weighted.RegularToralStabilizerProof
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Rational classes in a restricted covering diagram -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality RationalLie MulAction
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

namespace DiagramRestrictedClassesProof

open DiagramInnerClassProof DiagramLieCoverTorus DiagramLieCoverClass DiagramLeviCoverProof StableToralClassProof

/-- If representatives remain representatives and the larger stabilizers lie in the
smaller group, then every transporter between smaller points lifts. -/
private theorem compare_orbits {S N V W : Type} [Group S] [Group N] [MulAction S V]
    [MulAction N W] (π : S →* N) (i : V → W) (hi : Function.Injective i)
    (he : ∀ (l : S) x, i (l • x) = π l • i x) (C : Set V) (B : Set W)
    (hs : ∀ x ∈ C, stabilizer N (i x) ≤ π.range)
    (hr : ∀ (J : Type) (X : J → V), LieOrbitRepresentatives S C X →
      LieOrbitRepresentatives N B (fun j => i (X j))) :
    (∀ x ∈ C, ∀ y ∈ C, ∀ k : N, k • i x = i y ↔ ∃ l : S, π l = k ∧ l • x = y) ∧
    (∀ z ∈ B, ∃ x ∈ C, ∃ k : N, k • i x = z) := by
  let J := Quotient (Setoid.comap (fun x : C => x.val) (orbitRel S V))
  let X : J → V := fun j => j.out.val
  have hX : LieOrbitRepresentatives S C X := by
    refine ⟨fun j => j.out.property, ?_, fun j k h => (Quotient.out_equiv_out.mp h).symm⟩
    intro x hx
    let j : J := Quotient.mk _ ⟨x, hx⟩
    exact ⟨j, Quotient.exact j.out_eq.symm⟩
  have hY := hr J X hX
  constructor
  · intro x hx y hy k
    constructor
    · intro hk
      obtain ⟨a, l, hl⟩ := hX.covers x hx
      obtain ⟨b, m, hm⟩ := hX.covers y hy
      change l • X a = x at hl
      change m • X b = y at hm
      have h : ((π m)⁻¹ * (k * π l)) • i (X a) = i (X b) := by
        rw [mul_smul, mul_smul, ← he, hl, hk, ← hm, he, inv_smul_smul]
      have hab := hY.separates a b ⟨_, h⟩
      subst b
      have hmem := hs _ (hX.mem a) (mem_stabilizer_iff.mpr h)
      have hkπ : k ∈ π.range :=
        (π.range.mul_mem_cancel_right ⟨l, rfl⟩).mp
          ((π.range.mul_mem_cancel_left (π.range.inv_mem ⟨m, rfl⟩)).mp hmem)
      obtain ⟨u, rfl⟩ := hkπ
      exact ⟨u, rfl, hi ((he u x).trans hk)⟩
    · rintro ⟨l, rfl, rfl⟩
      exact (he l x).symm
  · intro z hz
    obtain ⟨j, k, hk⟩ := hY.covers z hz
    exact ⟨X j, hX.mem j, k, hk⟩

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramEllipticFace I r}

/-- Evaluation after pushing the cocharacter tensor uses the pulled back character. -/
private theorem eval_push {ν : p.datum.Y} (A : DiagramStandardFace p r ν)
    (x : K ⊗[ℤ] r.datum.Y) (χ : p.datum.X) :
    diagramToralPoint p.datum K (A.push.toLinearMap.baseChange K x) χ =
      diagramToralPoint r.datum K x (A.pull χ) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, diagramToralPoint_tmul, diagramToralPoint_tmul, A.pairing]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- Inclusion takes the smaller toral vector to the Weyl translate specified by the
elliptic face. A geometric conjugator for the smaller class maps to one for this translate. -/
private theorem maps_class (E : DiagramEllipticFace I r) (t : ToralPoint h.datum K)
    (x : K ⊗[ℤ] r.datum.Y) (hx : E.small.point t = diagramToralPoint r.datum K x) :
    Set.MapsTo (Lie.targetMapLinear E.face.incl F)
      (stableToralClass r.pin (E.small.point t)) (stableToralClass p.pin (I.point t)) := by
  let y := E.face.push.toLinearMap.baseChange K x
  have ho : toralOrbit Set.univ (I.point t) =
      toralOrbit Set.univ (diagramToralPoint p.datum K y) := by
    apply toralOrbit_eq_iff.mpr
    refine ⟨_, weightHom_mem_leviWeyl p.pin E.w, ?_⟩
    ext χ
    dsimp only [y]
    rw [eval_push, ← hx]
    change t (I.pull (E.w.val.weightEquiv.symm χ)) = t (E.small.pull (E.face.pull χ))
    rw [E.pull]
  intro X hX
  apply mem_of_orbit_eq p.pin _ ho.symm
  obtain ⟨u, hu⟩ := (mem_iff_vec r.pin _ X).mp hX
  refine (mem_iff_vec p.pin _ _).mpr ⟨u ≫ E.face.incl.hom.hom, ?_⟩
  dsimp only [y]
  rw [lieKernelMapLinear_targetMapLinear, adjoint_target, hu, hx, vec_torus E.face.torus]

/-- The two transported central terms agree after inclusion, since their extensions
are the same geometric toral vector. -/
private theorem center_eq (T : DiagramRestrictedShift D E s) {w : DiagramCenter K g.datum}
    {Z : s.lie} {Z' : n.lie} (hZ : IsDiagramCentralLie s.pin (T.small.center.baseChange K w) Z)
    (hZ' : IsDiagramCentralLie n.pin (D.center.baseChange K w) Z') :
    Lie.targetMapLinear T.face.incl F Z = Z' := by
  have hc : T.face.push.toLinearMap.baseChange K
      ((centralLattice s.datum).subtype.baseChange K (T.small.center.baseChange K w)) =
      (centralLattice n.datum).subtype.baseChange K (D.center.baseChange K w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact DiagramLeviShiftProof.baseChange_comm T.center w
  apply Lie.lieKernelMapLinear_base_injective F K n.group
  rw [lieKernelMapLinear_targetMapLinear, central_eq hZ, central_eq hZ', diagramCentralVector,
    ← vec_torus T.face.torus, hc]
  rfl

private theorem shift_square (T : DiagramRestrictedShift D E s) (Z : s.lie) (X : r.lie) :
    Lie.targetMapLinear T.face.incl F (T.small.shift Z X) =
      D.shift (Lie.targetMapLinear T.face.incl F Z) (Lie.targetMapLinear E.face.incl F X) := by
  rw [DiagramShiftData.shift, DiagramShiftData.shift, map_add, ← targetMapLinear_comp,
    ← targetMapLinear_comp, T.square]

/-- Apply the rational Levi comparison to the two shifted classes. Its stabilizer
conclusion is used at every smaller point, its representatives conclusion at one. -/
private theorem compare_levi [CharZero F] [IsAlgClosure F K] {ν : n.datum.Y}
    (A : DiagramStandardFace n s ν) (V : Set s.lie) (W : Set n.lie)
    (hne : V.Nonempty) (hmap : Set.MapsTo (Lie.targetMapLinear A.incl F) V W)
    {P : ToralPoint n.datum K} (hreg : ToralRegular P) (heq : W = stableToralClass n.pin P)
    (hV : ∀ x ∈ V, ∀ y, y ∈ V ↔ LieConjugateOver K x y)
    (hW : ∀ x ∈ W, ∀ y, y ∈ W ↔ LieConjugateOver K x y) :
    let i := Lie.targetMapLinear A.incl F
    let π := rationalPoints.map A.incl
    (∀ x ∈ V, ∀ y ∈ V, ∀ k : rationalPoints n.group, k • i x = i y ↔
      ∃ l : rationalPoints s.group, π l = k ∧ l • x = y) ∧
    (∀ z ∈ W, ∃ x ∈ V, ∃ k : rationalPoints n.group, k • i x = z) ∧
    ∀ (J : Type) (X : J → s.lie), LieOrbitRepresentatives (rationalPoints s.group) V X →
      LieOrbitRepresentatives (rationalPoints n.group) W (fun j => i (X j)) := by
  intro i π
  obtain ⟨A₀, a₀, ha, hi⟩ := A.split
  have hN : IsConnectedReductive n.group :=
    IsConnectedReductive.of_fieldExtension (K := K) n.pin.isConnectedReductive
  have hlevi (x : s.lie) (hx : x ∈ V) :=
    leviLieClasses (K := K) hN a₀ ha A.incl hi x
      (regularToralStabilizer n.pin P hreg (i x) (heq ▸ hmap hx)).1
  have hr : ∀ (J : Type) (X : J → s.lie), LieOrbitRepresentatives (rationalPoints s.group) V X →
      LieOrbitRepresentatives (rationalPoints n.group) W (fun j => i (X j)) := by
    obtain ⟨x, hx⟩ := hne
    have h₁ : V = {y | LieConjugateOver K x y} := Set.ext (hV x hx)
    have h₂ : W = {y | LieConjugateOver K (i x) y} := Set.ext (hW _ (hmap hx))
    rw [h₁, h₂]
    exact (hlevi x hx).2.2.2
  have : Mono A.incl.hom.hom := hi.1
  obtain ⟨htrans, hsurj⟩ := compare_orbits π i (Lie.targetMapLinear_injective A.incl F)
    (GeometricLie.target_smul s.group A.incl) V W (fun x hx => (hlevi x hx).1) hr
  exact ⟨htrans, hsurj, hr⟩

end DiagramRestrictedClassesProof

open DiagramRestrictedClassesProof

/-- The elliptic restriction identifies rational classes on the covering Lie
algebras, including the transporters measured by the central shifts. -/
theorem diagramRestrictedClasses : DiagramRestrictedClassesStatement := by
  intro F K _ _ _ _ _ m a h b g p n r s L I D E T hqs u v w hreg Zbar hZbar U hU
  unfold DiagramRestrictedShift.IdentifiesClasses
  intro C B j i inc
  obtain ⟨hpoint, -, -, hsmall⟩ := (diagramInnerClass E.small).2.2 u v w hreg
  obtain ⟨-, hC, hne, -⟩ := hsmall hU
  obtain ⟨-, -, -, hbig⟩ := (diagramInnerClass I).2.2 u v w hreg
  have hB := (hbig hU).2.1
  have hCB : Set.MapsTo j C B := by
    change C = _ at hC
    change B = _ at hB
    rw [hC, hB]
    exact maps_class E _ _ hpoint
  have hnonempty : C.Nonempty := hne hqs
  obtain ⟨-, ⟨Z, hZ, -⟩, hs⟩ := diagramLeviShift T.small u v w hreg Zbar hZbar hU
  obtain ⟨hregn, ⟨Z', hZ', -⟩, hn⟩ := diagramLeviShift D u v w hreg Zbar hZbar hU
  obtain ⟨hcs, hf, hV, -⟩ := hs Z hZ
  have hiZ : i Z = Z' := center_eq T hcs (hn Z' hZ').1
  subst Z'
  obtain ⟨-, hd, hW, -⟩ := hn (i Z) hZ'
  refine ⟨hnonempty, hCB, Z, hZ, hZ', ?_⟩
  intro f d
  have hsq : ∀ X, i (f X) = d (j X) := shift_square T Z
  have hmap : Set.MapsTo i (f '' C) (d '' B) := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨j X, hCB hX, (hsq X).symm⟩
  have hVe : f '' C = stableToralClass s.pin (T.small.point u v w) := hf.image_eq
  have hWe : d '' B = stableToralClass n.pin (D.point u v w) := hd.image_eq
  obtain ⟨ht, ho, hr⟩ := compare_levi T.face (f '' C) (d '' B) (hnonempty.image f) hmap
    hregn hWe (by rw [hVe]; exact hV) (by rw [hWe]; exact hW)
  refine ⟨hsq, ?_, ?_, ?_⟩
  · intro X hX X' hX' k
    rw [← hsq, ← hsq]
    exact ht _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩ k
  · intro Y hY
    obtain ⟨_, ⟨X, hX, rfl⟩, k, hk⟩ := ho _ ⟨Y, hY, rfl⟩
    exact ⟨X, hX, k, by rw [← hsq]; exact hk⟩
  · intro J X hX
    have heq : (fun l => i (f (X l))) = (fun l => d (j (X l))) := funext fun l => hsq (X l)
    rw [← heq]
    exact hr J (fun l => f (X l)) hX

end Langlands.Endoscopy.Weighted
