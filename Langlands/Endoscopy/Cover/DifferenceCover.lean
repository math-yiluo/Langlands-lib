import Langlands.Endoscopy.Cover.ComparisonRoots
import Langlands.Endoscopy.Cover.AdmissibleCharacter

/-! # The cover for the roots outside the endoscopic group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover
open TransferFactor

universe u

section
variable {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {S : Finset (splitCharacters F K T)}

/-- Restrict the root cover construction to a Galois-stable set closed under negation. -/
def CoverDatum.ofRootSet
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
    (h : IsGaloisRootSet (characterLattice.galoisRepresentation F K T) S) :
    CoverDatum F K T ↥S := by
  let ρ := characterLattice.galoisRepresentation F K T
  letI : Module.Free ℤ (splitCharacters F K T) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite hT).1
  refine {
    act := {
      toFun := fun s => {
        toFun := fun a => ⟨ρ s a.val, h.galois_mem s _ a.property⟩
        invFun := fun a => ⟨ρ s⁻¹ a.val, h.galois_mem s⁻¹ _ a.property⟩
        left_inv := fun a => Subtype.ext (ρ.inv_self_apply s _)
        right_inv := fun a => Subtype.ext (ρ.self_inv_apply s _) }
      map_one' := by ext a; change ρ 1 a.val = a.val; simp
      map_mul' := by intro s t; ext a; change ρ (s * t) a.val = ρ s (ρ t a.val); rw [map_mul]; rfl }
    neg := fun a => ⟨-a.val, h.neg_mem _ a.property⟩
    invol := fun a => Subtype.ext (neg_neg a.val)
    free := ?_
    commute := fun s a => Subtype.ext (map_neg (ρ s) a.val)
    label := Subtype.val
    galois := fun _ _ => rfl
    negative := fun _ => rfl }
  intro a ha
  have he : -a.val = a.val := congrArg Subtype.val ha
  have hz : (2 : ℤ) • a.val = 0 := by
    rw [two_zsmul]; exact neg_eq_iff_add_eq_zero.mp he
  exact h.zero_not_mem (((smul_eq_zero.mp hz).resolve_left (by decide)) ▸ a.property)

/-- At a symmetric orbit retain a tuple coordinate. At an asymmetric one retain
its ratio with the opposite coordinate, which is the root value. -/
def CoverDatum.IsTupleLift (D : CoverDatum F K T ↥S) (δ : Lie.AffinePoints T.toGrp F)
    (x : splitCharacters F K T → Kˣ) (p : D.lifts) : Prop :=
  D.forgetLift p = δ ∧ ∀ O, p.val.2 O =
    if D.Symmetric O.out then x O.out.val else D.value O.out δ

end

/-- In the double cover for the difference of root sets the genuine character
of the restricted χ-data evaluates to the classical second factor. -/
def DifferenceCoverStatement : Prop :=
  ComparisonRootsStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [TopologicalSpace F] [TopologicalSpace K]
    (G H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (T U : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) (f : U ≅ T),
    IsConnectedReductive G → IsConnectedReductive H → IsMaximalTorus i → IsMaximalTorus j →
    ∀ (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj U).toGrp →
    let ρ := characterLattice.galoisRepresentation F K T
    let R := rootFinset K i
    let S := R \ rootFinsetFrom K i j f.hom
    ∃ hS : IsGaloisRootSet ρ S,
      let D := CoverDatum.ofRootSet hT hS
      ∀ χ, IsChiDatum ρ R χ →
      D.IsChi (χ ∘ Subtype.val) ∧
      (IsContinuousChiDatum ρ R χ → D.IsContinuous (χ ∘ Subtype.val)) ∧
      (D.CharacterFormulas → IsContinuousChiDatum ρ R χ → ∃! θ, D.HasChiCharacter (χ ∘ Subtype.val) θ) ∧
      ∀ (γH : Lie.AffinePoints U.toGrp F) (a : splitCharacters F K T → Kˣ),
        let δ := pointImage f.hom γH
        let γT := pointValues F K T δ
        IsADatum ρ R a → (∀ α ∈ S, rootValue γT α ≠ 1) →
        (∃ x, IsRootTuple ρ S γT x ∧ ∀ α ∈ S, (x α : K) - (x (-α) : K) = a α) ∧
        ∀ x, IsRootTuple ρ S γT x →
          (∃! p, D.IsTupleLift δ x p) ∧
          ∀ p, D.IsTupleLift δ x p →
            D.projection (D.toCover (1, p)) = δ ∧
            D.orbitProduct (χ ∘ Subtype.val) p = tupleChi ρ S χ x ∧
            ∀ θ, D.HasChiCharacter (χ ∘ Subtype.val) θ →
              (∀ e, θ.val (D.toCover (e, p)) = (e : ℂˣ) * tupleChi ρ S χ x) ∧
              ((∀ α ∈ S, IsSymmetric ρ α → (x α : K) - (x (-α) : K) = a α) →
                deltaIIOf K i j f.hom a χ γH = (θ.val (D.toCover (1, p)) : ℂ))

end Langlands.Endoscopy.Cover
