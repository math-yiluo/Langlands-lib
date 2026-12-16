import Langlands.GroupScheme.TrivialTorsor
import Langlands.GroupScheme.TorsorChangeGroup
import Langlands.GroupScheme.SchemeActionOfPointLaws
import Langlands.GroupScheme.TorsorTwistPullback

/-! # Extending the structure group of a torsor -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S T : Scheme.{u}} {H G K : GroupScheme S}

/-- An equivariant map along a homomorphism of the two structure groups. -/
@[ext] structure Along (φ : H ⟶ G) (P : FppfTorsor H) (Q : FppfTorsor G) where
  hom : P.X ⟶ Q.X
  equivariant : ∀ {W : Over S} (h : W ⟶ H.X) (p : W ⟶ P.X),
    (h • p) ≫ hom = (h ≫ φ.hom.hom) • (p ≫ hom)

namespace Along

variable {φ : H ⟶ G} {P P' : FppfTorsor H} {Q Q' : FppfTorsor G}

def id (P : FppfTorsor H) : Along (𝟙 H) P P where
  hom := 𝟙 _
  equivariant h p := by
    change (h • p) ≫ 𝟙 _ = (h ≫ 𝟙 _) • (p ≫ 𝟙 _)
    simp

def comp {ψ : G ⟶ K} {R : FppfTorsor K} (i : Along φ P Q)
    (j : Along ψ Q R) : Along (φ ≫ ψ) P R where
  hom := i.hom ≫ j.hom
  equivariant h p := by
    rw [← Category.assoc, i.equivariant, j.equivariant, Category.assoc, Category.assoc]
    rfl

open TwistBaseChange in
def pullback (i : Along φ P Q) (b : T ⟶ S) :
    Along ((baseChange b).map φ) (P.pullback b) (Q.pullback b) where
  hom := (Over.pullback b).map i.hom
  equivariant {W} h p := by
    apply (point b Q.X W).injective
    erw [point_map b i.hom, point_smul b H P.X, i.equivariant, point_smul b G Q.X,
      point_map b i.hom, point_map b φ.hom.hom]

def changeGroup {H' G' : GroupScheme S} (i : Along φ P Q)
    (a : H ≅ H') (b : G ≅ G') (ψ : H' ⟶ G') (h : a.inv ≫ φ = ψ ≫ b.inv) :
    Along ψ (P.changeGroup a) (Q.changeGroup b) where
  hom := i.hom
  equivariant {W} g p := by
    rw [P.changeGroup_smul a, Q.changeGroup_smul b]
    let x : W ⟶ P.X := p
    change ((g ≫ a.inv.hom.hom) • x) ≫ i.hom = ((g ≫ ψ.hom.hom) ≫ b.inv.hom.hom) • (x ≫ i.hom)
    rw [i.equivariant, Category.assoc, Category.assoc]
    have eq : a.inv.hom.hom ≫ φ.hom.hom = ψ.hom.hom ≫ b.inv.hom.hom :=
      congrArg (fun f : H' ⟶ G => f.hom.hom) h
    rw [eq]

variable (φ)

private def rightActionHom : H.X ⊗ G.X ⟶ G.X :=
  snd H.X G.X * (fst H.X G.X ≫ φ.hom.hom)⁻¹

private theorem lift_rightAction {W : Over S} (h : W ⟶ H.X) (g : W ⟶ G.X) :
    lift h g ≫ rightActionHom φ = g * (h ≫ φ.hom.hom)⁻¹ := by
  rw [rightActionHom, MonObj.comp_mul, GrpObj.comp_inv, lift_snd, lift_fst_assoc]

/-- The left action of `H` on `G` by right multiplication by `φ(h)⁻¹`. -/
@[instance_reducible] def rightAction : ModObj H.X G.X :=
  schemeActionOfPointLaws (H := H) (rightActionHom φ) (by
    intro W g
    rw [lift_rightAction, MonObj.one_comp, inv_one, mul_one]) (by
    intro W h h' g
    rw [lift_rightAction, lift_rightAction, lift_rightAction, MonObj.mul_comp,
      mul_inv_rev, mul_assoc])

theorem smul_eq {W : Over S} (h : W ⟶ H.X) (g : W ⟶ G.X) :
    letI := rightAction φ
    h • g = g * (h ≫ φ.hom.hom)⁻¹ :=
  lift_rightAction φ h g

variable {φ} (i : Along φ P Q)

def orbit : P.X ⊗ G.X ⟶ Q.X :=
  snd P.X G.X • (fst P.X G.X ≫ i.hom)

@[reassoc] theorem lift_orbit {W : Over S} (p : W ⟶ P.X) (g : W ⟶ G.X) :
    lift p g ≫ i.orbit = g • (p ≫ i.hom) := by
  rw [orbit, ModObj.comp_smul, lift_snd, lift_fst_assoc]

theorem isIso_pair : IsIso (lift (fst P.X G.X) i.orbit) := by
  rw [isIso_iff_yoneda_map_bijective]
  intro W
  rw [Function.bijective_iff_existsUnique]
  intro z
  change ∃! a : W ⟶ P.X ⊗ G.X, a ≫ lift (fst _ _) i.orbit = z
  obtain ⟨g, hg, hu⟩ := Q.simplyTransitive (z ≫ fst _ _ ≫ i.hom) (z ≫ snd _ _)
  refine ⟨lift (z ≫ fst _ _) g, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
    · rw [Category.assoc, lift_snd, lift_orbit, Category.assoc, hg]
  · intro a ha
    subst z
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst]
    · rw [lift_snd]
      apply hu
      rw [Category.assoc, lift_fst_assoc, Category.assoc, lift_snd, orbit, ModObj.comp_smul]

variable [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]

/-- The map along `φ` exhibits the target as the contracted product. -/
def twist :
    letI := rightAction φ
    TwistedTorsor P (trivial G) := by
  letI := rightAction φ
  refine ⟨Q, i.orbit, ?_, i.isIso_pair, ?_⟩
  · intro W h p g
    change lift (h • p) (h • (show W ⟶ G.X from g)) ≫ i.orbit = _
    rw [smul_eq φ, i.lift_orbit, i.lift_orbit, i.equivariant, ← mul_smul, inv_mul_cancel_right]
  · intro W g p r
    change lift p (g * (show W ⟶ G.X from r)) ≫ i.orbit = _
    rw [i.lift_orbit, i.lift_orbit, mul_smul]

theorem compare (j : Along φ P' Q') (e : P ⟶ P') :
    ∃ a : Q ⟶ Q', i.hom ≫ a.iso.hom = e.iso.hom ≫ j.hom := by
  let _ := rightAction φ
  let a : Q ⟶ Q' := i.twist.map j.twist e (𝟙 _) (TwistedTorsor.Compatible.id H _)
  refine ⟨a, ?_⟩
  have t := i.twist.lift_map j.twist e (𝟙 _) (TwistedTorsor.Compatible.id H _)
    (𝟙 _) (1 : P.X ⟶ G.X)
  change lift (𝟙 _) (1 : P.X ⟶ G.X) ≫ i.orbit ≫ a.iso.hom =
    lift (𝟙 _ ≫ e.iso.hom) ((1 : P.X ⟶ G.X) ≫ 𝟙 _) ≫ j.orbit at t
  rw [← Category.assoc, i.lift_orbit, Category.id_comp, one_smul, Category.id_comp,
    Category.comp_id, j.lift_orbit, one_smul] at t
  exact t

omit [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem commute (φ : H ⟶ G) {W : Over S} (h : W ⟶ H.X) (g r : W ⟶ G.X) :
    letI := rightAction φ
    h • (g * r) = g * (h • r) := by
  let _ := rightAction φ
  rw [smul_eq φ, smul_eq φ, mul_assoc]

omit [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
private theorem comp_unit {W : Over S} (p : W ⟶ P.X) (q : P.X ⊗ G.X ⟶ Q.X) :
    p ≫ lift (𝟙 P.X) (1 : P.X ⟶ G.X) ≫ q = lift p 1 ≫ q := by
  rw [← Category.assoc, comp_lift, Category.comp_id, MonObj.comp_one]

private def ofTwist (φ : H ⟶ G) (P : FppfTorsor H) :
    letI := rightAction φ
    (D : TwistedTorsor P (trivial G)) → Along φ P D.Q := by
  letI := rightAction φ
  intro D
  let q : P.X ⊗ G.X ⟶ D.Q.X := D.q
  refine ⟨lift (𝟙 P.X) (1 : P.X ⟶ G.X) ≫ q, ?_⟩
  intro W h p
  rw [comp_unit (P := P) (Q := D.Q) _ q, comp_unit (P := P) (Q := D.Q) _ q]
  have t : lift (h • p) (h • (h ≫ φ.hom.hom)) ≫ q = lift p (h ≫ φ.hom.hom) ≫ q :=
    D.invariant h p (h ≫ φ.hom.hom)
  rw [smul_eq φ, mul_inv_cancel] at t
  rw [t]
  have u : lift p ((h ≫ φ.hom.hom) * 1) ≫ q =
      (h ≫ φ.hom.hom) • (lift p 1 ≫ q) :=
    D.equivariant (h ≫ φ.hom.hom) p (1 : W ⟶ G.X)
  rwa [mul_one] at u

theorem exists_extension (ht : TwistedTorsorStatement.{u}) (φ : H ⟶ G) (P : FppfTorsor H)
    [IsAffineHom H.X.hom] [IsAffineHom G.X.hom] :
    ∃ Q : FppfTorsor G, Nonempty (Along φ P Q) := by
  let _ := rightAction φ
  obtain ⟨D⟩ := ht P (trivial G) (fun h g r => commute φ h g r)
  exact ⟨D.Q, ⟨ofTwist φ P D⟩⟩

end Along
end Langlands.GroupScheme.FppfTorsor
