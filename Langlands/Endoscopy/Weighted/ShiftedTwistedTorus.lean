import Langlands.Endoscopy.Weighted.ShiftedPairingAdjoint

/-! # The twisted differential and the geometric orbit embedding -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization CocharacterComplex TwistedConjugacy
open GeometricIntegralForms LatticeExponential Multiplicative _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace GeometricIntegralForms
variable {W X Y : Type} [TopologicalSpace W] [AddCommGroup X] [AddCommGroup Y]

/-- Continuity of a dual cochain tested on each cocharacter. -/
def continuousDual (z : W → Dual X) : Prop := ∀ x, Continuous (fun w => z w x)

theorem continuousDual_one : continuousDual (1 : W → Dual X) := fun _ => continuous_const

theorem continuousDual_map (f : X →+ Y) (z : W → Dual Y) (hz : continuousDual z) :
    continuousDual (dualMap f ∘ z) := fun x => hz (ofAdd (f x.toAdd))

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {T U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem post_id (x : Lattice F K T) : post F K (𝟙 T) x = x := by
  change x ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (𝟙 T) = x
  rw [_root_.CategoryTheory.Functor.map_id, Category.comp_id]

/-- Action on the dual torus by precomposition with the inverse automorphism. -/
def dualTwist (K : Type) [Field K] [Algebra F K] (θ : T ≅ T) : MulAut (Dual (Lattice F K T)) where
  toFun := dualMap (post F K θ.inv)
  invFun := dualMap (post F K θ.hom)
  map_mul' := map_mul _
  left_inv b := by
    apply MonoidHom.ext
    intro x
    change b (ofAdd (post F K θ.inv (post F K θ.hom x.toAdd))) = b (ofAdd x.toAdd)
    rw [post_comp, θ.hom_inv_id, post_id]
  right_inv b := by
    apply MonoidHom.ext
    intro x
    change b (ofAdd (post F K θ.hom (post F K θ.inv x.toAdd))) = b (ofAdd x.toAdd)
    rw [post_comp, θ.inv_hom_id, post_id]

/-- Retain the ambient dual complex in geometric coordinates. -/
def identityMap [Group W] {A B : Type} [CommGroup A] [CommGroup B] (D : TorusComplex W A B) : D.Map D where
  f₀ := MonoidHom.id _
  f₁ := MonoidHom.id _
  eq₀ _ _ := rfl
  eq₁ _ _ := rfl
  comm _ := rfl
  regular _ h := h

end GeometricIntegralForms

namespace ShiftedClass.TorusPlacement
variable {F K : Type} [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (GeometricLie.Points K p.group) (extend K p.group X)
    (GeometricLie.Points K T.toGrp)}
  {P : B.TorusPlacement i} (A : UpperTorus T d)
  {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)

/-- A twist of the ambient torus fixing the lower torus, together with a
    morphism to the torus used for the adjoint coordinates. -/
structure Twist (P : B.TorusPlacement i) where
  θ : P.T ≅ P.T
  fixed : (Additive.ofMul P.intoTorus : P.S ⟶ P.T) ≫ θ.hom = Additive.ofMul P.intoTorus
  V : CommGroupScheme (Spec (CommRingCat.of F))
  torus : IsTorus V.toGrp
  ad : P.T ⟶ V

namespace Twist
variable (R : P.Twist)

/-- Apply the covering map, then `1 - θ` and the map to adjoint coordinates. -/
def twisted : (P.choice h).scTorus ⟶ R.V :=
  (P.choice h).scToTorus ≫ (𝟙 P.T - R.θ.hom) ≫ R.ad

theorem killed : P.intoPreimage A h f hsq ≫ R.twisted h = 0 := by
  unfold twisted
  rw [← Category.assoc, ← P.square A h f hsq]
  change (P.differential A ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T)) ≫
    (𝟙 P.T - R.θ.hom) ≫ R.ad = 0
  let a : P.S ⟶ P.T := Additive.ofMul P.intoTorus
  have hf : a ≫ R.θ.hom = a := R.fixed
  have hz : a ≫ (𝟙 P.T - R.θ.hom) ≫ R.ad = 0 := by
    rw [← Category.assoc, Preadditive.comp_sub, Category.comp_id, hf, sub_self, zero_comp]
  change (P.differential A ≫ a) ≫ (𝟙 P.T - R.θ.hom) ≫ R.ad = 0
  rw [Category.assoc, hz, comp_zero]

variable {J Y : Type} [Group J] [MulAction (K ≃ₐ[F] K) Y] {H : TwistedSpace J Y}
  {ρ : GeometricLie.Points K C →* J}
  (U : PinnedTorus (GeometricIntegralForms.points K (R.twisted h)) H ρ)
  (hs : U.sc = (ambient K (P.choice h)).sc)

/-- The orbit embedding uses the lift to the same preimage torus as abelianization. -/
def embedding : OrbitEmbedding d U where
  incl := p.group.affinePointsTarget f (CommAlgCat.of F K)
  equivariant σ g := (conjugate_comp f σ g).symm
  j := kernelPoints K (R.killed A h f hsq)
  restrict a := by
    rw [hs]
    exact (congrArg (ambient K (P.choice h)).sc
      (P.inclusion_preimage A h f hsq (d.e a)).symm).trans
      ((P.inclusion d h f hsq).val.stabilizer a)

variable {W : Type} [Group W] [TopologicalSpace W] (π : W →* (K ≃ₐ[F] K))

/-- The dual square in geometric cocharacter coordinates. -/
def restriction : ((lattices π (P.choice h).scToTorus).dual continuousDual).Map
    ((lattices π (P.differential A)).dual continuousDual) :=
  (latticeMap π (P.square A h f hsq)).dual (continuousDual_map _)

include R in
theorem invariant (b : Dual (Lattice F K P.T)) :
    (restriction (P := P) A h f hsq π).f₀ (dualTwist K R.θ b) =
      (restriction (P := P) A h f hsq π).f₀ b := by
  let a : P.S ⟶ P.T := Additive.ofMul P.intoTorus
  have he : a ≫ R.θ.inv = a := by
    have hf : a ≫ R.θ.hom = a := R.fixed
    calc
      _ = (a ≫ R.θ.hom) ≫ R.θ.inv := by rw [hf]
      _ = a := by rw [Category.assoc, R.θ.hom_inv_id, Category.comp_id]
  apply MonoidHom.ext
  intro x
  change b (ofAdd (post F K R.θ.inv (post F K a x.toAdd))) = b (ofAdd (post F K a x.toAdd))
  rw [post_comp, he]

end Twist
end ShiftedClass.TorusPlacement
end Langlands.Endoscopy.Weighted
