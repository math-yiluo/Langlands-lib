import Langlands.Ngo.RegularCentralizer
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.StabilizerTransportProof
import Langlands.GroupScheme.Lie.BaseChange

/-! # Affine points of the stabilizer of the Kostant section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.ActionStabilizer
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (b : SchemeAction G (Lie.vectorScheme G))
  (ε : Over.mk (algebraBaseMap k R) ⟶ Lie.vectorScheme G)

local notation "J" => regularCentralizer b ε
local notation "iJ" => regularCentralizerInclusion b ε

variable (A : Type u) [CommRing A] [Algebra k A] [Algebra R A] [IsScalarTower k R A]

section
omit [IsAffineHom G.X.hom]
variable {H : GroupScheme (Spec (CommRingCat.of R))}
  (i : H ⟶ (GroupScheme.baseChange (algebraBaseMap k R)).obj G)

def ambientPoint : Lie.AffinePoints H A →* Lie.AffinePoints G A :=
  (Lie.affineBaseChangeEquiv k R G A).toMonoidHom.comp
    (affinePointsTarget H i (CommAlgCat.of R A))

theorem ambientPoint_left (a : Lie.AffinePoints H A) :
    (ambientPoint A i a).left = (a ≫ i.hom.hom).left ≫ pullback.fst G.X.hom (algebraBaseMap k R) :=
  Lie.affineBaseChangeEquiv_left k R G A _

theorem ambientPoint_injective [Mono i.hom.hom] : Function.Injective (ambientPoint A i) := by
  intro a a' h
  exact (cancel_mono i.hom.hom).mp ((Lie.affineBaseChangeEquiv k R G A).injective h)

variable {A} {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

theorem ambientPoint_map (f : A →ₐ[R] B) (a : Lie.AffinePoints H A) :
    ambientPoint B i (Lie.affineMap H f a) = Lie.affineMap G (f.restrictScalars k) (ambientPoint A i a) := by
  change Lie.affineBaseChangeEquiv k R G B (Lie.affineMap H f a ≫ i.hom.hom) =
    Lie.affineMap G (f.restrictScalars k) (Lie.affineBaseChangeEquiv k R G A (a ≫ i.hom.hom))
  rw [← Lie.affineBaseChangeEquiv_naturality]
  exact congrArg (Lie.affineBaseChangeEquiv k R G B) (Category.assoc _ _ _)

theorem exists_ambientPoint_iff (g : Lie.AffinePoints G A) :
    (∃ a, ambientPoint A i a = g) ↔
    (Lie.affineBaseChangeEquiv k R G A).symm g ∈ (SubgroupFunctor.range i).carrier
      ((algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))) := by
  rw [SubgroupFunctor.mem_range]
  exact exists_congr fun _ => (Lie.affineBaseChangeEquiv k R G A).eq_symm_apply.symm

end

/-- The stabilizer point in the original group, forgetting the base change. -/
abbrev jPoint : Lie.AffinePoints (R := CommRingCat.of R) J A →* Lie.AffinePoints G A :=
  ambientPoint (R := R) (H := J) (G := G) A iJ

abbrev jPoint_left (a : Lie.AffinePoints (R := CommRingCat.of R) J A) :=
  ambientPoint_left (R := R) (H := J) (G := G) A iJ a

theorem jPoint_injective : Function.Injective (jPoint b ε A) := by
  have : IsAffineHom (Lie.vectorScheme G).hom := (Lie.vectorPoints_spec G).1
  have : Mono (iJ).hom.hom := (isClosedSubgroup_fibreInclusion b ε).mono_overHom
  exact ambientPoint_injective A iJ

variable {A} {B : Type u} [CommRing B] [Algebra k B] [Algebra R B] [IsScalarTower k R B]

abbrev jPoint_map (f : A →ₐ[R] B) (a : Lie.AffinePoints (R := CommRingCat.of R) J A) :=
  ambientPoint_map (R := R) (H := J) (G := G) iJ f a

/-- An element of the group is a point of the stabilizer precisely when it fixes
    the value of the section at the structure map. -/
theorem exists_jPoint_iff (g : Lie.AffinePoints G A) :
    (∃ a, jPoint b ε A a = g) ↔
    b.act g ((algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)).op ≫ ε) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R A)).op ≫ ε := by
  let U := (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A))
  let e := Lie.affineBaseChangeEquiv k R G A
  let d := Lie.affineBaseTestIso k R A
  let h := e.symm g
  have hbase : (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom k R A)).op = d.inv ≫ basePoint (Z := Over.mk (algebraBaseMap k R)) U := by
    apply Over.OverMorphism.ext
    exact (Category.id_comp _).symm
  have hmem := mem_range_fibreInclusion_iff b ε U h
  refine (exists_ambientPoint_iff (R := R) (H := J) (G := G) iJ g).trans (hmem.trans ?_)
  rw [hbase, Category.assoc]
  refine (cancel_epi d.inv).symm.trans ?_
  rw [b.naturality]
  have he' : d.inv ≫ baseChangePointsEquiv (algebraBaseMap k R) G U h = g := e.apply_symm_apply _
  exact iff_of_eq (congrArg (fun z => b.act z (d.inv ≫ basePoint (Z := Over.mk (algebraBaseMap k R)) U ≫ ε) = _) he')

end Langlands.Ngo.Cameral
