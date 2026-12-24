import Langlands.Stabilization.Elliptic.LocalTorusTransport
import Langlands.Endoscopy.Cover.FiniteFieldChange
import Langlands.GroupScheme.Torus.CocharacterFieldValue

/-! # Local evaluation of a cocharacter over an intermediate field -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.LocalTorusComparison

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open GroupScheme.TorusPointsTensorGalois StarActionFiniteStage cocharacterLattice

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 45000

variable (F E L : Type) [Field F] [NumberField F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (hT : IsTorus T.toGrp)

local notation "K" => AlgebraicClosure F
local notation "M" => AlgebraicClosure L
local notation "X" => cocharacterLattice (baseChanged F E T)

/-- Evaluate at a unit in a field above the field of definition of the cocharacter. -/
def evalOn (A D P : Type) [Field A] [Field D] [Field P]
    [Algebra A D] [Algebra A P] [Algebra D P] [IsScalarTower A D P]
    (S : CommGroupScheme (Spec (CommRingCat.of A)))
    (v : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap A D)).obj S)) (u : Pˣ) :
    Lie.AffinePoints S.toGrp P :=
  WeilGm.cocharacterValue A D S (CommGroupScheme.groupHom v) P u

private def basePoint (A D P : Type) [Field A] [Field D] [Field P]
    [Algebra A D] [Algebra A P] [Algebra D P] [IsScalarTower A D P]
    (S : CommGroupScheme (Spec (CommRingCat.of A))) (a : Lie.AffinePoints S.toGrp P) :
    Lie.AffinePoints ((CommGroupScheme.baseChange (algebraBaseMap A D)).obj S).toGrp P :=
  (Lie.affineBaseChangeEquiv A D S.toGrp P).symm a

/-- Evaluate a cocharacter defined over the test field itself. -/
def evalTop (A P : Type) [Field A] [Field P] [Algebra A P]
    (S : CommGroupScheme (Spec (CommRingCat.of A)))
    (v : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap A P)).obj S)) (u : Pˣ) :=
  evalOn A P P S v u

/-- Evaluation at the top field agrees with evaluation before extending scalars. -/
theorem evalTop_towerExtension (A D P : Type) [Field A] [Field D] [Field P]
    [Algebra A D] [Algebra A P] [Algebra D P] [IsScalarTower A D P]
    (S : CommGroupScheme (Spec (CommRingCat.of A)))
    (v : cocharacterLattice (baseChanged A D S)) (u : Pˣ) :
    evalTop A P S (towerExtension A D P S v) u = evalOn A D P S v u :=
  cocharacterValue_towerExtension A D P S v u

/-- Evaluate a cocharacter over `E` at a local unit using the embedding through `j`. -/
abbrev atEmbeddingValue (x : X) (u : Mˣ) : LocalPoints F L T :=
  let emb := j.comp (IsScalarTower.toAlgHom F E K)
  let : Algebra E M := emb.toRingHom.toAlgebra
  let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' emb.comp_algebraMap.symm
  evalOn F E M T x u

section Comparison

variable (P : Type) [Field P] [Algebra F P] [Algebra L P] [IsScalarTower F L P]
local notation "d" => algebraBaseMap F L
local notation "i" => towerIsoOf d (algebraBaseMap L P) T
    (algebraBaseMap F P) (Lie.algebraBaseMap_tower (k := F) («K» := L) (L := P))
local notation "TL" => Functor.obj (CommGroupScheme.baseChange d) T
local notation "TP" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F P)) T

omit [NumberField F] [Algebra E K] [IsScalarTower F E K] in
private theorem value_of_congr [Algebra E P] [IsScalarTower F E P]
    (x : X) (u : Pˣ) (v : cocharacterLattice TP)
    (hv : v = towerExtension F E P T x) :
    basePoint F L P T (evalOn F E P T x u) =
      evalTop L P TL (cocharacterLattice.congr (i) v) u := by
  have h := cocharacterValue_towerIso F L P T (cocharacterLattice.congr (i) v) u
  have he : cocharacterLattice.congr (i).symm (cocharacterLattice.congr (i) v) =
      towerExtension F E P T x := ((cocharacterLattice.congr (i)).symm_apply_apply v).trans hv
  rw [he, cocharacterValue_towerExtension] at h
  exact (Lie.affineBaseChangeEquiv F L T.toGrp P).symm_apply_eq.mpr h

omit [NumberField F] [Algebra E K] [IsScalarTower F E K] in
private theorem value_compare [Algebra E P] [IsScalarTower F E P]
    (x : X) (u : Pˣ) (v : cocharacterLattice TP) (hv : v = towerExtension F E P T x)
    (f : Lie.AffinePoints T.toGrp P → Lie.AffinePoints (TL).toGrp P)
    (hf : ∀ a, basePoint F L P T a = f a)
    (y : cocharacterLattice (baseChanged L P TL)) (hy : y = cocharacterLattice.congr (i) v) :
    f (evalOn F E P T x u) = evalTop L P TL y u := by
  exact ((hf _).symm.trans (value_of_congr F E L T P x u v hv)).trans
    (congrArg (fun z => evalTop L P TL z u) hy.symm)

end Comparison

omit [NumberField F] in
private theorem pointEquiv_apply (a : LocalPoints F L T) :
    basePoint F L M T a = pointEquiv F L T a := rfl

omit [Algebra E K] [IsScalarTower F E K] in
private theorem chart_apply (z : cocharacterLattice (baseChanged F K T)) :
    letI : Algebra K M := j.toRingHom.toAlgebra
    letI : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
    letI : CommRing M := (AlgebraicClosure.instField L).toCommRing
    chart F L T j hT z = cocharacterLattice.congr
      (towerIsoOf (algebraBaseMap F L) (algebraBaseMap L M) T
        (algebraBaseMap F M) (Lie.algebraBaseMap_tower (k := F) («K» := L) (L := M)))
      (towerExtension F K M T z) := by rfl

/-- Evaluation commutes with the local comparison on points and on cocharacters. -/
theorem pointEquiv_value (x : X) (u : Mˣ) :
    pointEquiv F L T (atEmbeddingValue F E L T j x u) =
      evalTop L M ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj T)
        (chart F L T j hT (towerExtension F E K T x)) u := by
  let emb := j.comp (IsScalarTower.toAlgHom F E K)
  let : Algebra E M := emb.toRingHom.toAlgebra
  let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' emb.comp_algebraMap.symm
  let : Algebra K M := j.toRingHom.toAlgebra
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_eq' j.comp_algebraMap.symm
  let : IsScalarTower E K M := IsScalarTower.of_algebraMap_eq fun a => rfl
  exact value_compare F E L T M x u (towerExtension F K M T (towerExtension F E K T x))
    (Cover.towerExtension_towerExtension F E K M T x) (pointEquiv F L T) (pointEquiv_apply F L T)
    (chart F L T j hT (towerExtension F E K T x)) (chart_apply F L T j hT _)

end Langlands.Stabilization.Elliptic.LocalTorusComparison
