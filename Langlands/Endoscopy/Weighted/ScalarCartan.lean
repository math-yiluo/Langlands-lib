import Langlands.Endoscopy.Weighted.ScalarCellMap
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Torus.WeightBaseChange

/-! # Transport of Cartan representatives in the pinned cell -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ScalarPinning
open StableToralClassProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

section Tangent

variable {k l : Type u} [Field k] [Field l] [Algebra k l]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k l

private theorem coord_base (hT : IsSplitTorus T.toGrp) (ξ : lieKernel T.toGrp k)
    (χ : characterLattice T) :
    coord (T := (CommGroupScheme.baseChange b).obj T)
      (Lie.kernelFieldExtension (K := l) T.toGrp ξ) (characterLattice.baseChange b T χ) =
      algebraMap k l (coord ξ χ) := by
  have h : (Lie.kernelBaseChangeEquiv k l T.toGrp l
      (Lie.kernelFieldExtension (K := l) T.toGrp ξ)).val =
      (lieKernelMap T.toGrp (Algebra.ofId k l) ξ).val :=
    congrArg Subtype.val (MulEquiv.apply_symm_apply _ _)
  rw [Lie.kernelBaseChangeEquiv_val] at h
  obtain ⟨e, he, hn⟩ := toralTangent k T hT
  unfold coord
  rw [Lie.characterValue_baseChange k l, h, ← he l, hn k l (Algebra.ofId k l) ξ,
    AlgHom.comp_apply, he k]
  rfl

private theorem coord_iso {T T' : CommGroupScheme (Spec (CommRingCat.of k))}
    (t : T ≅ T') (ξ : lieKernel T.toGrp k) (χ : characterLattice T) :
    coord (T := T') (Lie.targetMap (CommGroupScheme.groupHom t.hom) k ξ) (t.inv ≫ χ) =
      coord ξ χ := by
  unfold coord
  change (Lie.characterValue (t.inv ≫ χ)
    (ξ.val ≫ (CommGroupScheme.groupHom t.hom).hom.hom) : DualNumber k).snd = _
  rw [← Lie.characterValue_comp, Iso.hom_inv_id_assoc]

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of l))} [IsAffineHom H.X.hom]
  {p : SplitPinning G} {q : SplitPinning H} {D : BasedDatum} {S : Set D.I}

private theorem coord_regular (A : LeviCoordinates p D S) (z : RegularCartan p)
    {X : ToralPoint D k} (hz : z.x = A.coordinates X) (χ : D.X) :
    coord z.ξ (A.weight χ) = X χ := by
  unfold coord
  rw [← z.tangent, hz, A.coordinates_apply]

/-- Extend a torus tangent and transport it along an identification of the
extended torus with the torus in the upper pinning. -/
def transportTangent {U : CommGroupScheme (Spec (CommRingCat.of l))}
    (t : (CommGroupScheme.baseChange b).obj T ≅ U) :
    lieKernel T.toGrp k →* lieKernel U.toGrp l :=
  (Lie.targetMap (CommGroupScheme.groupHom t.hom) l).comp
    (Lie.kernelFieldExtension (K := l) T.toGrp)

private theorem tangent_map
    (t : (CommGroupScheme.baseChange b).obj p.torus ≅ q.torus)
    (A : LeviCoordinates p D S) (A' : LeviCoordinates q D S)
    (hw : ∀ χ, A'.weight χ =
      t.inv ≫ characterLattice.baseChange b p.torus (A.weight χ))
    {X : ToralPoint D k} {X' : ToralPoint D l}
    (hX : ∀ χ, X' χ = algebraMap k l (X χ))
    (z : RegularCartan p) (z' : RegularCartan q)
    (hz : z.x = A.coordinates X) (hz' : z'.x = A'.coordinates X') :
    transportTangent t z.ξ = z'.ξ := by
  rw [transportTangent, MonoidHom.comp_apply]
  apply coord_injective q.isSplitTorus
  intro ψ
  obtain ⟨χ, rfl⟩ := A'.weight.surjective ψ
  rw [coord_regular A' z' hz', hw, coord_iso]
  refine (coord_base (l := l) p.isSplitTorus z.ξ (A.weight χ)).trans ?_
  rw [coord_regular A z hz, hX]

private theorem vector_map
    (f : (GroupScheme.baseChange b).obj G ⟶ H)
    (t : (CommGroupScheme.baseChange b).obj p.torus ≅ q.torus)
    (hs : (GroupScheme.baseChange b).map p.inclusion ≫ f =
      CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (z : RegularCartan p) (z' : RegularCartan q)
    (ht : transportTangent t z.ξ = z'.ξ) :
    ((Lie.targetMapLinear f l).toAddMonoidHom.comp
      (Lie.kernelFieldExtension (K := l) G).toAdditive) z.vector = z'.vector := by
  apply Additive.toMul.injective
  change Lie.targetMap f l (Lie.kernelFieldExtension (K := l) G
    (Lie.targetMap p.inclusion k z.ξ)) = Lie.targetMap q.inclusion l z'.ξ
  rw [Lie.kernelFieldExtension_target, ← Lie.targetMap_comp_apply, hs,
    Lie.targetMap_comp_apply]
  exact congrArg (Lie.targetMap q.inclusion l) ht

private theorem cartan_square
    (f : (GroupScheme.baseChange b).obj G ⟶ H)
    (t : (CommGroupScheme.baseChange b).obj p.torus ≅ q.torus)
    (hs : (GroupScheme.baseChange b).map p.inclusion ≫ f =
      CommGroupScheme.groupHom t.hom ≫ q.inclusion)
    (A : LeviCoordinates p D S) (A' : LeviCoordinates q D S)
    (hw : ∀ χ, A'.weight χ =
      t.inv ≫ characterLattice.baseChange b p.torus (A.weight χ))
    (M : PinnedOrbit.CellMap p q)
    (hM : M.lie = (Lie.targetMapLinear f l).toAddMonoidHom.comp
      (Lie.kernelFieldExtension (K := l) G).toAdditive)
    {X : ToralPoint D k} {X' : ToralPoint D l}
    (hX : ∀ χ, X' χ = algebraMap k l (X χ))
    (z : RegularCartan p) (z' : RegularCartan q)
    (hz : z.x = A.coordinates X) (hz' : z'.x = A'.coordinates X') :
    M.lie z.vector = z'.vector := by
  rw [hM]
  exact vector_map f t hs z z' (tangent_map t A A' hw hX z z' hz hz')

end Tangent

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  (K L : Type u) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
  [Algebra E L] [IsScalarTower F E L] [IsScalarTower F K L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  (P : GaloisPinningData F E G) [Algebra.IsAlgebraic E L] [LocallyOfFiniteType G.X.hom]
  {D : BasedDatum} {S : Set D.I} (A : LeviCoordinates P.toSplitPinning D S)

theorem cellMap_lie :
    (cellMap K L P).lie = (Lie.targetMapLinear (groupIso (E := E) K L G).hom L).toAddMonoidHom.comp
      (Lie.kernelFieldExtension (K := L) ((GroupScheme.baseChange (algebraBaseMap F E)).obj G)).toAdditive :=
  rfl

/-- The Lie map on pinned cells takes a regular Cartan vector to the one
whose toral parameter has the extended coordinates. -/
theorem cellMap_cartan {X : ToralPoint D E} {X' : ToralPoint D L}
    (hX : ∀ χ, X' χ = algebraMap E L (X χ))
    (z : RegularCartan P.toSplitPinning) (z' : RegularCartan (extend K L P).toSplitPinning)
    (hz : z.x = A.coordinates X) (hz' : z'.x = (coordinates K L P A).coordinates X') :
    (cellMap K L P).lie z.vector = z'.vector :=
  cartan_square (p := P.toSplitPinning) (q := (extend K L P).toSplitPinning)
    (groupIso (E := E) K L G).hom (torusIso K L P) (square K L P)
    A (coordinates K L P A) (weight K L P A) (cellMap K L P)
    (cellMap_lie K L P) hX z z' hz hz'

end Langlands.Endoscopy.Weighted.ScalarPinning
