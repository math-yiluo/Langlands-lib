import Langlands.Stabilization.Geometric.Descent.TrivialQuotient
import Langlands.Stabilization.Geometric.CentralCharacter
import Langlands.Galois.SepClosureExtension

/-! # Localization of fields and of the rank-zero central datum -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme Langlands.Global
open Langlands.FieldTheory Langlands.GroupScheme.TorusExistence
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

section Closures

variable (F K : Type u) [Field F] [Field K] [CharZero F] [CharZero K] [Algebra F K]

/-- Extend the given field map to the algebraic closures and restrict automorphisms. -/
def ClosureMap.ofAlgebra : ClosureMap F K := by
  let j := algebraMap F K
  let e : AlgebraicClosure F →+* AlgebraicClosure K := sepClosureMap j
  let r : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup F :=
    ⟨sepClosureRes (Ω := AlgebraicClosure F) (Ω₁ := AlgebraicClosure K) j,
      continuous_sepClosureRes (Ω := AlgebraicClosure F) (Ω₁ := AlgebraicClosure K) j⟩
  let m : (Over.map (algebraBaseMap F K)).obj (barSpec K) ⟶ barSpec F :=
    Over.homMk (Spec.map (CommRingCat.ofHom e)) (by
      change Spec.map (CommRingCat.ofHom e) ≫ algebraBaseMap F (AlgebraicClosure F) =
        algebraBaseMap K (AlgebraicClosure K) ≫ algebraBaseMap F K
      unfold algebraBaseMap
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      exact sepClosureMap_algebraMap j a)
  refine ⟨m, r, ?_⟩
  intro σ
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv σ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom e) =
    Spec.map (CommRingCat.ofHom e) ≫
      Spec.map (CommRingCat.ofHom (AlgEquiv.toRingEquiv (r σ)).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext a
  exact (sepClosureMap_sepClosureRes j σ a).symm

end Closures

namespace Descent.TrivialQuotient

variable {F : Type u} [Field F]

theorem hom_ext {H : GroupScheme (Spec (CommRingCat.of F))}
    (f g : (trivialTorus F).toGrp ⟶ H) : f = g := by
  apply Grp.hom_ext
  have hid : 𝟙 (trivialTorus F).toGrp.X = 1 := (subsingleton_points _).elim _ _
  rw [← Category.id_comp f.hom.hom, ← Category.id_comp g.hom.hom, hid,
    MonObj.one_comp, MonObj.one_comp]

/-- The unit section in each component, compatible with all frames. -/
def torus [CharZero F] (G : MultipleGroup F) : CentralTorus G where
  Z := trivialTorus F
  induced := induced F
  embed i := trivialTorusHom (G.component i).G
  closed i := by
    let := (G.component i).reductive.isAffineHom
    exact isClosedSubgroup_trivialTorusHom _
  central _ := central
  compatible := by
    intro h _ i j T a z
    have hz : z = 1 := (subsingleton_points T).elim _ _
    rw [hz, MonObj.one_comp, MonObj.one_comp, map_one]

variable [NumberField F] (G : GlobalKGroup F)

/-- The split rank-zero torus with its base-change identifications. -/
def globalTorus : GlobalCentralTorus G where
  toCentralTorus := torus G.toMultipleGroup
  localTorus v := torus (G.localGroup v).toMultipleGroup
  identify v := splitTorus.baseChangeIso (algebraBaseMap F (AtPlace F v)) PEmpty
  localizes := by
    intro v i
    let e := splitTorus.baseChangeIso (algebraBaseMap F (AtPlace F v)) PEmpty.{u + 1}
    apply (cancel_epi e.inv).mp
    exact hom_ext _ _

/-- The principal-trivial continuous adelic character on the rank-zero torus. -/
def globalCharacter : (globalTorus G).Character where
  character := character F
  principal := character_principal

theorem globalCharacter_unitary : (globalCharacter G).IsUnitary :=
  character_unitary

theorem globalCharacter_onPlaces (S : Finset (Place F)) :
    (globalCharacter G).onPlaces S = 1 := by
  apply MonoidHom.ext
  intro x
  have hx : x = 1 := funext fun _ => (subsingleton_points _).elim _ _
  rw [hx, map_one, map_one]

end Descent.TrivialQuotient

end Langlands.Stabilization.Geometric
