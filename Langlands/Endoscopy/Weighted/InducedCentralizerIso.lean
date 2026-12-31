import Langlands.Endoscopy.Weighted.InducedCentralizerAction
import Langlands.GroupScheme.Torus.AbsoluteCharacterIsomorphism

/-! # Isomorphism of the original and induced centralizer tori -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Langlands.Ngo
open GroupScheme.TorusPointsTensorGalois Nonstandard Langlands.Ngo.Nonstandard
open GroupScheme.StarActionIndependence LocalDuality GeometricLie Multiplicative
open scoped CategoryTheory.MonObj

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000


open Opposite

variable {k : Type u} [Field k]
local notation "Ω" => SeparableClosure k

/-- Pullback along the descended isomorphism realizes the prescribed character map. -/
theorem pullback_isoOfEquivariantAbsoluteEquiv
    {T U : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsMultiplicativeType T.toGrp) (hU : IsMultiplicativeType U.toGrp)
    (e : geometricCharacters T ≃ₗ[ℤ] geometricCharacters U)
    (he : ∀ (s : Gal(Ω/k)) χ, e (characterLattice.galoisRepresentation k Ω T s χ) =
      characterLattice.galoisRepresentation k Ω U s (e χ)) (χ : geometricCharacters T) :
    (CommGroupScheme.baseChange (algebraBaseMap k Ω)).map
      (characterLattice.isoOfEquivariantAbsoluteEquiv hT hU e he).hom ≫ χ = e χ := by
  let X := MultiplicativeTypeGroup.characterFunctor k
  let A : MultiplicativeTypeGroup k := ⟨T, hT⟩
  let B : MultiplicativeTypeGroup k := ⟨U, hU⟩
  let : X.IsEquivalence := multiplicativeTypeAbsoluteEquivalence k
  let e' : ((X.obj (op A)).representation).Equiv ((X.obj (op B)).representation) :=
    Representation.Equiv.mk e (fun s => LinearMap.ext (he s))
  let i : X.obj (op A) ≅ X.obj (op B) :=
    FGDiscreteGaloisModule.toRep.preimageIso (Rep.mkIso e')
  change (FGDiscreteGaloisModule.toRep.map (X.map (X.preimage i.hom))).hom χ = e χ
  rw [Functor.map_preimage]
  let R := FGDiscreteGaloisModule.toRep (k := k)
  let t : R.obj (X.obj (op A)) ≅ R.obj (X.obj (op B)) := Rep.mkIso e'
  change (R.map (R.preimage (X := X.obj (op A)) (Y := X.obj (op B)) t.hom)).hom χ = e χ
  rw [Functor.map_preimage]
  rfl

namespace RootInduction
variable {D : BasedDatum} {Γ Δ : Type*} [Group Γ] [Group Δ] {ρ σ : Γ →* D.datum.Aut}
  {S M : Set D.I} (E : RootInduction ρ σ S M) (f : Δ →* Γ)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Δ] {π : UnramifiedQuotient F Δ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π (σ.comp f) M} {e : V ≃ₗ[ℝ] RealCocharacters D} {U : LocalLieFamily C e}
  {X Y : ToralPoint D (SeparableClosure F)} {b : RegularParameter π (ρ.comp f) S}

local notation "K" => SeparableClosure F
local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)
variable (B : InducedDatum (ρ.comp f) (S := S) ⟨S, Set.Subset.rfl⟩)
   {Y₀ : B.AtPlace π e} (A : U.OrdinaryChart (E.localImage f b) X)
   (H : Y₀.U.OrdinaryChart (B.restrict.map b) (X.comp B.restrict.e.toLinearMap))

/-- The isomorphism over the local field attached to two matching ordinary charts. -/
def centralizerIso : A.T ≅ H.T :=
  characterLattice.isoOfEquivariantAbsoluteEquiv H.hm.1.isMultiplicativeType
    A.hm.1.isMultiplicativeType (E.centralizerCharacters f B A H)
      (E.centralizerCharacters_galois f B A H)

theorem centralizerIso_character (x : B.H.X) :
    (BC).map (E.centralizerIso f B A H).hom ≫ H.characters x = A.characters (B.restrict.e x) := by
  unfold centralizerIso
  rw [pullback_isoOfEquivariantAbsoluteEquiv, E.centralizerCharacters_apply]

theorem centralizerIso_root (i : B.H.I) :
    (BC).map (E.centralizerIso f B A H).hom ≫ H.characters (B.H.datum.root i) =
      A.characters (D.datum.root (B.index i)) := by
  rw [E.centralizerIso_character, B.root]

theorem centralizerIso_coroot (i : B.H.I) :
    A.cocharacters (D.datum.coroot (B.index i)) ≫ (BC).map (E.centralizerIso f B A H).hom =
      H.cocharacters (B.H.datum.coroot i) := by
  apply H.datum.flip.toPerfPair.injective
  refine LinearMap.ext fun χ => ?_
  obtain ⟨x, rfl⟩ := H.characters.surjective χ
  change H.datum.toLinearMap (H.characters x) _ = H.datum.toLinearMap (H.characters x) _
  rw [H.geometric.1, H.pairing, B.pairing, ← A.pairing, latticePairing_apply,
    Category.assoc, E.centralizerIso_character]
  rfl

end RootInduction
end Langlands.Endoscopy.Weighted
