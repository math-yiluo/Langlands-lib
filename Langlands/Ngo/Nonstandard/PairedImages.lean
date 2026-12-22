import Langlands.Ngo.Nonstandard.PairedBase
import Langlands.Ngo.Nonstandard.PairedCoinvariants
import Langlands.Ngo.Nonstandard.PairedPointedMonodromyProof
import Langlands.Ngo.PointedMonodromyProof

/-! # The paired monodromy images of a twisted parameter -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open AlgebraicGeometry CategoryTheory Opposite
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard
open Hitchin
universe u v i j y z

attribute [local instance] finite_weylGroup
variable {k : Type u} [Field k] {X : Over (Spec (.of k))}

/-- The image of geometric Galois monodromy in a line frame, an outer
frame and a cameral lift over a separable closure of the field. -/
def IsTwistedMonodromyImage {A : BasedDatum.{i,u,y}} {G : Type v} [Group G]
    {ρ : EtaleRightTorsor X.left G} {a : G →* A.datum.Aut} {M : ToralTwist X.hom ρ a}
    {δ : ToralDilation k A.datum} (L : M.Dilation δ) (W : M.Weyl) (D : LineBundle X.left)
    {F : Type u} [Field F] (r : Spec (.of F) ⟶ X.left) (c : Over.mk r ⟶ L.twistedBase D)
    (H : Subgroup (A.datum.weylGroup ⋊[weylAction a] G)) : Prop :=
  let Ω := SeparableClosure F
  ∃ (l : LineFrame D (Over.mk r)) (s : ρ.F.obj (op (geometricTest r Ω)))
    (x : geometricTest r Ω ⟶ M.space.bundle)
    (π : (Ω ≃ₐ[F] Ω) →* A.datum.weylGroup ⋊[weylAction a] G),
    x ≫ M.cover = geometricProjection r Ω ≫ (scalarTwist (.ofGm L.baseAction) D).chart l c ∧
    W.IsPointedMonodromy r s x π ∧ H = π.range

/-- Restriction of a test to a point with its own residue field. -/
abbrev residueTest {S : Scheme.{u}} (T : Over S) (p : T.left) :
    Over.mk (T.left.fromSpecResidueField p ≫ T.hom) ⟶ T :=
  Over.homMk (T.left.fromSpecResidueField p) rfl

/-- Test monodromy over the residue field itself, before any extension of it. -/
def IsMonodromyAt {A : BasedDatum.{i,u,y}} {G : Type v} [Group G]
    {ρ : EtaleRightTorsor X.left G} {a : G →* A.datum.Aut} {M : ToralTwist X.hom ρ a}
    {δ : ToralDilation k A.datum} (L : M.Dilation δ) (W : M.Weyl) (D : LineBundle X.left)
    {T : Over X.left} (c : T ⟶ L.twistedBase D) (p : T.left)
    (H : Subgroup (A.datum.weylGroup ⋊[weylAction a] G)) : Prop :=
  IsTwistedMonodromyImage (A := A) L W D (F := T.left.residueField p)
    (T.left.fromSpecResidueField p ≫ T.hom) (residueTest T p ≫ c) H

namespace PairedCoefficients
attribute [local instance] group
variable (P : PairedCoefficients.{u,v,i,j,y,z} X) (W : P.M.Weyl) (V : P.N.Weyl)
  (D : LineBundle X.left)

private theorem frame {F : Type u} [Field F] (r : Spec (.of F) ⟶ X.left) :
    Nonempty (LineFrame D (Over.mk r)) := by
  let y := r (IsLocalRing.closedPoint F)
  let U := D.trivializingOpen y
  have h : Set.range r ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim (α := PrimeSpectrum F) z (IsLocalRing.closedPoint F)]
    exact D.mem_trivializingOpen y
  let f : Over.mk r ⟶ Over.mk U.ι := Over.homMk (IsOpenImmersion.lift U.ι r h)
    (IsOpenImmersion.lift_fac _ _ _)
  exact ⟨(localFrame D y).restrict f⟩

/-- Transport a single pointed geometric lift to obtain the two images. -/
theorem pairedImages {F : Type u} [Field F] (r : Spec (.of F) ⟶ X.left)
    (c : Over.mk r ⟶ P.L.twistedBase D) (hc : c.left ⁻¹ᵁ P.L.twistedRegular D = ⊤) :
    ∃ H : Subgroup (P.A.datum.weylGroup ⋊[weylAction P.a] P.G),
      IsTwistedMonodromyImage (A := P.A) P.L W D r c H ∧
      IsTwistedMonodromyImage (A := P.B) P.R V D r (c ≫ (P.coeffIso D).hom)
        (H.map (pairedWeylEquiv P.ψ P.a P.b P.together).toMonoidHom) := by
  obtain ⟨l⟩ := frame D r
  let d := (scalarTwist (.ofGm P.L.baseAction) D).chart l c
  rw [P.L.preimage_twistedRegular l] at hc
  let Ω := SeparableClosure F
  obtain ⟨⟨s⟩, ⟨x, hx⟩, _⟩ := pointedOrbit P.A.base W (algebraBaseMap F Ω ≫ r)
    (geometricProjection r Ω ≫ d) P.good.2.1 (P.M.regular_comp hc _)
  obtain ⟨π, hπ, _⟩ := pointedMonodromy P.A.base W r d Ω P.good.2.1 hc s x hx
  let E := pairedWeylEquiv P.ψ P.a P.b P.together
  have coords (q) : (E q).left = pairedWeyl P.ψ q.left ∧ (E q).right = q.right := by
    have H := pairedWeylEquiv_spec P.ψ P.a P.b P.together q
    exact ⟨H.1, H.2.1⟩
  have hπ' := pairedPointedMonodromy P.ψ (pairedWeyl P.ψ) W V P.g P.h E
    (pairedUnits P.ψ k k P.good).2.1 (pairedWeyl_spec P.ψ) P.paired coords r s x π hπ
  refine ⟨π.range, ⟨l, s, x, π, hx, hπ, rfl⟩,
    ⟨l, s, x ≫ P.g.hom, E.toMonoidHom.comp π, ?_, hπ', (MonoidHom.range_comp _ _).symm⟩⟩
  rw [Category.assoc, P.square_regular.1, ← Category.assoc, hx, Category.assoc]
  unfold coeffIso Dilation.Equivariant.mapIso
  dsimp only
  erw [Dilation.Equivariant.map_chart P.equivariant.2 (scalarTwist _ D) (scalarTwist _ D) l c]

/-- At each regular point there are actual monodromy images with the
same finiteness test. The point may be generic in a curve fibre. -/
theorem pairedImagesAt [Finite P.G] {T : Over X.left} (c : T ⟶ P.L.twistedBase D)
    (p : T.left) (hp : c.left p ∈ P.L.twistedRegular D) :
    ∃ H K, IsMonodromyAt (A := P.A) P.L W D c p H ∧
      IsMonodromyAt (A := P.B) P.R V D (c ≫ (P.coeffIso D).hom) p K ∧
      K = H.map (pairedWeylEquiv P.ψ P.a P.b P.together).toMonoidHom ∧
      (Finite (Representation.Coinvariants ((cameralRepresentation P.a).comp H.subtype)) ↔
        Finite (Representation.Coinvariants ((cameralRepresentation P.b).comp K.subtype))) := by
  have hc : (residueTest T p ≫ c).left ⁻¹ᵁ P.L.twistedRegular D = ⊤ := by
    apply top_unique
    intro q _
    change c.left (T.left.fromSpecResidueField p q) ∈ P.L.twistedRegular D
    rw [Scheme.fromSpecResidueField_apply]
    exact hp
  obtain ⟨H, hH, hK⟩ := P.pairedImages W V D (F := T.left.residueField p)
    (T.left.fromSpecResidueField p ≫ T.hom) (residueTest T p ≫ c) hc
  rw [Category.assoc] at hK
  have : Finite (P.A.datum.weylGroup ⋊[weylAction P.a] P.G) :=
    Finite.of_equiv _ SemidirectProduct.equivProd.symm
  exact ⟨H, _, hH, hK, rfl, finite_paired_coinvariants_iff P.ψ P.a P.b P.together H⟩

end PairedCoefficients
end Langlands.Ngo.Nonstandard
