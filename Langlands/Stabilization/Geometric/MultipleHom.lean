import Langlands.Stabilization.Geometric.Frame
import Langlands.GroupScheme.Rational.LeviSubgroup
import Langlands.GroupScheme.Rational.RootSubgroupStructureStatement
import Langlands.GroupScheme.Torus.Induced

/-! # Homomorphisms, Levi subgroups and central embeddings of multiple groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [CharZero F]

/-- A family of rational homomorphisms with its map on component sets. -/
structure ComponentMap (M G : MultipleGroup F) where
  index : M.Index → G.Index
  map : ∀ i, (M.component i).G ⟶ (G.component (index i)).G

variable {M G : MultipleGroup F}

/-- The component isomorphism squares commute on all geometric tests. -/
def ComponentMap.Intertwines (θ : ComponentMap M G)
    (f : Frame M.component) (h : Frame G.component) : Prop :=
  ∀ i j {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
    (x : T ⟶ (M.component j).G.X),
    (f.ψ i j).toFun a x ≫ (θ.map i).hom.hom =
      (h.ψ (θ.index i) (θ.index j)).toFun a (x ≫ (θ.map j).hom.hom)

/-- An invertible component map preserving the isomorphisms for some frames,
with no condition on their cochains. -/
def ComponentMap.IsWeakIso (θ : ComponentMap M G) : Prop :=
  Function.Bijective θ.index ∧ (∀ i, IsIso (θ.map i)) ∧
    ∃ f ∈ M.frames, ∃ h ∈ G.frames, θ.Intertwines f h

/-- The rational homomorphism condition includes compatibility of the lifted cochains
for the same pair of frames as in the isomorphism squares. -/
structure MultipleHom (M G : MultipleGroup F) extends ComponentMap M G where
  mapSC : ∀ i, (M.component i).sc ⟶ (G.component (index i)).sc
  lift : ∀ i, mapSC i ≫ (G.component (index i)).π ≫ (G.component (index i)).d =
    (M.component i).π ≫ (M.component i).d ≫ map i
  compatible : ∃ f ∈ M.frames, ∃ h ∈ G.frames, toComponentMap.Intertwines f h ∧
    ∀ i j σ, h.u (index i) (index j) σ = f.u i j σ ≫ (mapSC i).hom.hom

/-- The homomorphism on the rational points of one component. -/
def ComponentMap.onPoints (θ : ComponentMap M G) (i : M.Index) :
    (M.component i).points →* (G.component (θ.index i)).points :=
  rationalPoints.map (θ.map i)

/-- A rational Levi component of a rational parabolic. -/
def IsLeviIn {L H : GroupScheme (Spec (CommRingCat.of F))} (m : L ⟶ H) : Prop :=
  ∃ (P : GroupScheme (Spec (CommRingCat.of F))) (p : P ⟶ H) (l : L ⟶ P),
    IsParabolicSubgroup p ∧ IsRationalLeviSubgroup l ∧ l ≫ p = m

/-- Arthur's set `I(Mᵢ)`. The transported image must be the base change of
a Levi defined over `F` for some frame of the ambient multiple group. -/
def MultipleGroup.leviIndices (G : MultipleGroup F) (i : G.Index)
    {L : GroupScheme (Spec (CommRingCat.of F))} (m : L ⟶ (G.component i).G) :
    Set G.Index :=
  {j | ∃ h ∈ G.frames, ∃ (N : GroupScheme (Spec (CommRingCat.of F)))
    (n : N ⟶ (G.component j).G), IsLeviIn n ∧
    ∀ {T : Over (Spec (CommRingCat.of F))} (a : T ⟶ barSpec F)
      (y : T ⟶ (G.component j).G.X),
      (∃ x : T ⟶ L.X, (h.ψ j i).toFun a (x ≫ m.hom.hom) = y) ↔
      ∃ z : T ⟶ N.X, z ≫ n.hom.hom = y}

/-- A Levi embedding of multiple groups. Its index map may have proper image. -/
structure LeviEmbedding (M G : MultipleGroup F) extends MultipleHom M G where
  injective : Function.Injective index
  levi : ∀ i, IsLeviIn (map i)
  indices : ∀ i, Set.range index = G.leviIndices (index i) (map i)

/-- A common central induced torus identified in all components by every frame. -/
structure CentralTorus (G : MultipleGroup F) where
  Z : CommGroupScheme (Spec (CommRingCat.of F))
  induced : IsInducedTorus Z
  embed : ∀ i, Z.toGrp ⟶ (G.component i).G
  closed : ∀ i, IsClosedSubgroup (embed i)
  central : ∀ i, IsCentral (embed i)
  compatible : ∀ h ∈ G.frames, ∀ i j {T : Over (Spec (CommRingCat.of F))}
    (a : T ⟶ barSpec F) (z : T ⟶ Z.toGrp.X),
    (h.ψ i j).toFun a (z ≫ (embed j).hom.hom) = z ≫ (embed i).hom.hom

/-- The common torus on a Levi has the same embedding in the ambient component. -/
def LeviEmbedding.RespectsCenter (m : LeviEmbedding M G) (Z : CentralTorus G)
    (Z' : CentralTorus M) (e : Z'.Z.toGrp ≅ Z.Z.toGrp) : Prop :=
  ∀ i, Z'.embed i ≫ m.map i = e.hom ≫ Z.embed (m.index i)

/-- The componentwise exactness of an extension by an induced torus.
The projection preserves the frame data and bijects component sets. -/
structure CentralExtension (H G : MultipleGroup F) extends MultipleHom H G where
  kernel : CentralTorus H
  bijective : Function.Bijective index
  quotient : ∀ i, RelativeRoot.IsFppfQuotient (SubgroupFunctor.range (kernel.embed i)) (map i)

end Langlands.Stabilization.Geometric
