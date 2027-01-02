import Langlands.Endoscopy.LieGlobal.LieHasse
import Langlands.Endoscopy.LieGlobal.LieBoundaryProof
import Langlands.Endoscopy.LieGlobal.AdelicBoundaryProof
import Langlands.Endoscopy.LieGlobal.StableClassesProof
import Langlands.Stabilization.TwistedElliptic.TorusHasseFinite
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Counting rational Lie classes in one adelic orbit -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Global Weighted.GeometricLie StableOrbit Stabilization.TwistedElliptic

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace LieHasse

variable {k : Type} [Field k] [NumberField k]
  {G T : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {X Y : Additive (lieKernel G k)}

local notation "K" => AlgebraicClosure k
local notation "R" => adelicLieOrbits G

private theorem change_base (h : (geometricLieOrbits K G).r X Y) :
    ∃ p : LieClasses K X → LieClasses K Y, ∀ c, ∃ g : Points k G,
      adjoint G k g (classVector K Y (p c)) = classVector K X c := by
  let S := geometricLieOrbits K G
  have hc (c : LieClasses K X) := classVector_covers K (X := Y) (Y := classVector K X c)
    (S.trans (S.symm h) (classVector_stable K X c))
  choose p hp using hc
  exact ⟨p, hp⟩

private theorem undo {p : LieClasses K X → LieClasses K Y} {q : LieClasses K Y → LieClasses K X}
    (hp : ∀ c, ∃ g : Points k G, adjoint G k g (classVector K Y (p c)) = classVector K X c)
    (hq : ∀ b, ∃ g : Points k G, adjoint G k g (classVector K X (q b)) = classVector K Y b) :
    Function.LeftInverse q p := by
  intro c
  obtain ⟨g, hg⟩ := hp c
  obtain ⟨a, ha⟩ := hq (p c)
  apply classVector_unique K X _ _ (g * a)
  rw [map_mul, Module.End.mul_apply, ha, hg]

private theorem rebase (c : LieClasses K X) :
    let Y := classVector K X c
    Nonempty (rationalFibre X (adelicClass X c) ≃
      {b : LieClasses K Y // (R).r Y (classVector K Y b)}) := by
  let Y := classVector K X c
  have h : (geometricLieOrbits K G).r X Y := classVector_stable K X c
  obtain ⟨p, hp⟩ := change_base h
  obtain ⟨q, hq⟩ := change_base ((geometricLieOrbits K G).symm h)
  let e : LieClasses K X ≃ LieClasses K Y := ⟨p, q, undo hp hq, undo hq hp⟩
  refine ⟨Equiv.subtypeEquiv e (fun b => ?_)⟩
  obtain ⟨g, hg⟩ := hp b
  have had : (R).r (classVector K Y (e b)) (classVector K X b) := by
    refine ⟨Lie.affineMap G (Algebra.ofId k (Adeles k)) g, ?_⟩
    rw [← hg]
    exact (adjoint_naturality G (Algebra.ofId k (Adeles k)) g _).symm
  change adelicClass X b = adelicClass X c ↔ (R).r Y (classVector K Y (e b))
  constructor
  · intro hbc
    have h' := Quotient.exact hbc
    exact (R).symm ((R).trans had h')
  · intro hbc
    apply Quotient.sound
    exact (R).symm ((R).trans hbc had)

private theorem over_base (i : T ⟶ G)
    (hi : (Lie.elementCentralizer G X.toMul).IsRepresentedBy i) :
    Nonempty ({b : LieClasses K X // (R).r X (classVector K X b)} ≃ ShaOne.Relative i) := by
  obtain ⟨e, he⟩ := lieBoundary X i hi
  let q (a : GaloisH1.Kernel i) := IsLocallyTrivial a.val
  let s : Subtype q ≃ ShaOne.Relative i :=
    { toFun := fun a => ⟨⟨a.val.val, a.property⟩, a.val.property⟩
      invFun := fun a => ⟨⟨a.val.val, a.property⟩, a.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(Equiv.subtypeEquiv e ?_).trans s⟩
  intro b
  let g := classTransporter (Geom G) (extend K G X) b
  obtain ⟨z, hz, hσ⟩ := he g
  rw [show rationalClass _ _ g = b from rationalClass_classTransporter b] at hz
  change (R).r X (classVector K X b) ↔ IsLocallyTrivial (e b).val
  rw [hz]
  exact adelicBoundary X (classVector K X b) i hi g.val z (extend_endpoint K G X g).symm hσ

end LieHasse

theorem lieHasse : LieHasseStatement := by
  intro k _ _ G _ _ hG X a c hc T i hT hi
  subst a
  obtain ⟨e⟩ := LieHasse.rebase c
  obtain ⟨s⟩ := LieHasse.over_base i hi
  have h := hT.isConnectedReductive_of_fieldSplitting
  let := hG.smooth
  let := h.smooth
  let := h.isAffineHom
  let := h.connectedSpace
  let f := (e.trans s).trans (ShaOne.relativeHasseEquiv i)
  let := HasseFinite.finite_torus_hasseKernel hT
  let : Finite (NumberFieldHasseKernel.Relative (F := k) i) := by
    unfold NumberFieldHasseKernel.Relative
    infer_instance
  exact ⟨Finite.of_injective f f.injective, ⟨e.trans s⟩, ⟨f⟩⟩

end Langlands.Endoscopy.LieGlobal
