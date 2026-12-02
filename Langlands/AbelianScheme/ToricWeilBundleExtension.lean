import Langlands.AbelianScheme.PoincareMultiplicationComparison
import Langlands.AlgebraicGeometry.Picard.SmoothDvrBundleComparison
import Langlands.GroupScheme.Torus.ToricPairingSpecialization

/-! # Extending the Poincaré line bundle and its multiplication comparison -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme Langlands.GroupScheme.ToricPairing

namespace Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

variable {W K : Type u} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
  [Field K] [Algebra W K] [IsFractionRing W K]

local notation "S" => Spec (CommRingCat.of W)
local notation "b" => Spec.algebraMap W K
local notation "ε" => ToricPairing.unitPoint

variable {G : GroupScheme (Spec (CommRingCat.of W))}
  {A : AbelianScheme (Spec (CommRingCat.of K))}
  (P : PolarizedFiniteLevel.Prerequisites.{u}) (D : PolarizedFiniteLevel.DualWitness A)
  (lam : A ⟶ D.dual P)

local notation "L" => (dualPointFamily A D.hasDual (groupHom lam).hom.hom).obj.carrier
local notation "m" n:arg => (GroupScheme.multiplication G (n : ℤ)).hom.hom
local notation "mₖ" n:arg => (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom

include P D lam in
/-- Over a smooth connected trait model, the generic Poincaré family extends with
trivializations on both unit axes and a comparison of the multiplication pullbacks. -/
theorem exists_toricWeilBundle [Smooth G.X.hom] [QuasiCompact G.X.hom]
    [IsSeparated G.X.hom] [GeometricallyConnected G.X.hom] [IsCommMonObj G.X]
    (j : A.X.left ⟶ G.X.left)
    (h : IsPullback j A.X.hom G.X.hom b)
    (he : (ε A.toGrp).left ≫ j = b ≫ (ε G).left)
    (n : ℕ) (hn : (mₖ n).left ≫ j = j ≫ (m n).left) :
    ∃ B : LineBundle (square G.X),
      Nonempty ((pb (squareMap (X := G.X) (X' := A.X) j h.w)).obj B.obj ≅ L) ∧
      Nonempty ((pb (unitFirst G)).obj B.obj ≅ structureModule G.X.left) ∧
      Nonempty ((pb (unitSecond G)).obj B.obj ≅ structureModule G.X.left) ∧
      Nonempty ((pb (mapSecond (m n))).obj B.obj ≅ (pb (mapFirst (m n))).obj B.obj) := by
  let p := pullback.fst G.X.hom G.X.hom ≫ G.X.hom
  let q := pullback.fst A.X.hom A.X.hom ≫ A.X.hom
  let k : square A.X ⟶ square G.X := squareMap (X := G.X) (X' := A.X) j h.w
  let e : S ⟶ square G.X :=
    ToricPairing.point (ε G) (ε G)
  have he₀ : e ≫ p = 𝟙 S := by
    exact (pullback.lift_fst_assoc _ _ _ _).trans (ε G).w
  have hk : IsPullback k q p b := squareMap_isPullback j h.w h
  have : Smooth p := inferInstanceAs (Smooth (pullback.fst G.X.hom G.X.hom ≫ G.X.hom))
  have : QuasiCompact p := inferInstanceAs (QuasiCompact (pullback.fst G.X.hom G.X.hom ≫ G.X.hom))
  have : IsSeparated p := inferInstanceAs (IsSeparated (pullback.fst G.X.hom G.X.hom ≫ G.X.hom))
  have : GeometricallyConnected p := GeometricallyConnected.comp (pullback.fst _ _) G.X.hom
  let L₀ := (RigidifiedLineBundle.forget _).obj (dualPointFamily A D.hasDual (groupHom lam).hom.hom)
  obtain ⟨B, ⟨i⟩⟩ := exists_lineBundle_extension_of_smoothDvr p k q hk L₀
  have inj := smoothDvr_generic_pullback_injective G.X.hom (ε G).left (ε G).w j A.X.hom h
  have inj₂ := smoothDvr_generic_pullback_injective p e he₀ k q hk
  let transported {U V : Scheme.{u}} (d : V ⟶ U)
      {a : U ⟶ square G.X} {a' : V ⟶ square A.X} (ha : a' ≫ k = d ≫ a) :
      (pb d).obj ((pb a).obj B.obj) ≅ (pb a').obj L :=
    (squarePullbackIso a a' d k ha B.obj).symm ≪≫ (pb a').mapIso i
  have axis {a : G.X.left ⟶ square G.X} {a' : A.X.left ⟶ square A.X}
      (ha : a' ≫ k = j ≫ a) (F : (pb a').obj L ≅ structureModule A.X.left) :
      Nonempty ((pb a).obj B.obj ≅ structureModule G.X.left) := by
    have hrel : cls ((LineBundle.pullback a).obj B) = cls (LineBundle.trivial G.X.left) := by
      apply inj
      exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _
        (transported j ha ≪≫ F ≪≫ (pullbackUnitIso j).symm))
    obtain ⟨e⟩ := LineBundle.isoClass_eq_iff.mp hrel
    exact ⟨(LineBundle.forget _).mapIso e⟩
  obtain ⟨F₁⟩ := nonempty_poincareHomParameterUnitIso P D lam
  have F₂ : (pb (unitSecond A.toGrp)).obj L ≅ structureModule A.X.left :=
    poincareHomPrimalUnitIso P D lam
  obtain ⟨C⟩ := nonempty_poincareMultiplicationIso P D lam (n : ℤ)
  have hC : (pb (mapSecond (mₖ n))).obj L ≅ (pb (mapFirst (mₖ n))).obj L := C
  have hrel : cls ((LineBundle.pullback (mapSecond (m n))).obj B) =
      cls ((LineBundle.pullback (mapFirst (m n))).obj B) := by
    apply inj₂
    exact LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _
      (transported k (mapSecond_squareMap j h.w hn) ≪≫ hC ≪≫
        (transported k (mapFirst_squareMap j h.w hn)).symm))
  obtain ⟨C₀⟩ := LineBundle.isoClass_eq_iff.mp hrel
  exact ⟨B, ⟨i⟩, axis (unitFirst_squareMap j h.w he) F₁,
    axis (unitSecond_squareMap j h.w he) F₂, ⟨(LineBundle.forget _).mapIso C₀⟩⟩

end Langlands.AbelianScheme
