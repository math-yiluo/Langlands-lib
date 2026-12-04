import Langlands.Correspondence.Laumon.ConnectedUnitPullback

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

private theorem unitConjugation_map_eq {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory D] {F G : C ⥤ D} (e : F ≅ G) {U : C}
    (s : 𝟙_ D ≅ F.obj U) (t : 𝟙_ D ≅ G.obj U) (z : U ⟶ U) :
    s.hom ≫ F.map z ≫ s.inv = t.hom ≫ G.map z ≫ t.inv := by
  apply unitConjugation_eq s (e.app U ≪≫ t.symm)
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% (e.hom.naturality z)]

private theorem leftInverse_eq_of_injective {C D : Type*} {f : C → D} {a b : D → C}
    (ha : Function.LeftInverse a f) (hb : Function.LeftInverse b f)
    (hi : Function.Injective a) (z : D) : a z = b z :=
  (hb (a z)).symm.trans (congrArg b (hi (ha (a z))))

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ
local notation "ε" f => pullbackUnitIso ℓ f

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- Pull back an endomorphism of the coefficient unit through its monoidal identification. -/
def pullbackUnitEnd (f : X ⟶ Y) (z : 𝟙_ (D Y) ⟶ 𝟙_ (D Y)) :
    𝟙_ (D X) ⟶ 𝟙_ (D X) :=
  (ε f).hom ≫ (L f).map z ≫ (ε f).inv

private theorem pullbackUnitEnd_structure_leftInverse (a : RationalPoint X) :
    Function.LeftInverse (pullbackUnitEnd ℓ a) (pullbackUnitEnd ℓ (toPoint X)) := by
  intro z
  let e : (L (toPoint X) ⋙ L a) ≅ 𝟭 (D (point k)) :=
    (boundedConstructibleUpperStarComp Λ ℓ a (toPoint X)).symm ≪≫
      eqToIso (congrArg (fun h : point k ⟶ point k ↦ L h) (toPoint_ext _ _)) ≪≫
      boundedConstructibleUpperStarId Λ ℓ (point k)
  have h := unitConjugation_map_eq e ((ε a) ≪≫ (L a).mapIso (ε (toPoint X))) (Iso.refl _) z
  have h' : pullbackUnitEnd ℓ a (pullbackUnitEnd ℓ (toPoint X) z) = z ≫ 𝟙 _ := by
    simpa only [pullbackUnitEnd, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom,
      Functor.mapIso_inv, Functor.map_comp, Functor.comp_map, Functor.id_map,
      Iso.refl_hom, Iso.refl_inv, Category.assoc, Category.id_comp] using h
  exact h'.trans (Category.comp_id z)

/-- The pullbacks of an endomorphism of the coefficient unit to two rational points of
a preconnected scheme agree. -/
theorem pullback_unit_end_eq_of_preconnected [PreconnectedSpace X.left]
    (a b : RationalPoint X) (z : 𝟙_ (D X) ⟶ 𝟙_ (D X)) :
    pullbackUnitEnd ℓ a z = pullbackUnitEnd ℓ b z :=
  leftInverse_eq_of_injective
    (pullbackUnitEnd_structure_leftInverse ℓ a) (pullbackUnitEnd_structure_leftInverse ℓ b)
    (pullback_unit_end_injective_of_preconnected ℓ a) z

variable {A B : Over (Spec (.of k))} [QuasiCompact A.hom] [QuasiCompact B.hom]
  {p : X ⟶ Y} {a : RationalPoint Y} {i : A ⟶ X}

/-- A relative class on a proper morphism has equal integrals in any two rational fibres
of a preconnected base. -/
theorem relativeFibreSection_integral_eq [IsProper p.left] [PreconnectedSpace Y.left]
    [IsProper A.hom] [IsProper B.hom] {b : RationalPoint Y} {j : B ⟶ X}
    (sqA : IsPullback i (toPoint A) p a) (sqB : IsPullback j (toPoint B) p b)
    (γ : 𝟙_ (D X) ⟶ (R p).obj (𝟙_ (D Y))) :
    (relativeFibreSection ℓ sqA γ).integral = (relativeFibreSection ℓ sqB γ).integral := by
  have : IsProper (toPoint A).left := by rw [toPoint_left]; infer_instance
  have : IsProper (toPoint B).left := by rw [toPoint_left]; infer_instance
  let t := relativeIntegral ℓ p γ
  have hA : pullbackUnitEnd ℓ a t = (relativeFibreSection ℓ sqA γ).integral.asHom :=
    (map_relativeIntegral ℓ sqA γ).trans
      (relativeIntegral_toPoint ℓ A (relativeFibreSection ℓ sqA γ))
  have hB : pullbackUnitEnd ℓ b t = (relativeFibreSection ℓ sqB γ).integral.asHom :=
    (map_relativeIntegral ℓ sqB γ).trans
      (relativeIntegral_toPoint ℓ B (relativeFibreSection ℓ sqB γ))
  exact End.ext (hA.symm.trans ((pullback_unit_end_eq_of_preconnected ℓ a b t).trans hB))

end Langlands.Henniart.Laumon
