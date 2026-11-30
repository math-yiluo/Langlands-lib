import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorStatement
import Langlands.AbelianScheme.FiniteKernelSplitSemiabelianStatement
import Langlands.AbelianScheme.StrictHenselianIsogenyFactorFiniteKernelStatement
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Descent to an isogeny factor from a finite-kernel map to a semiabelian group

`StrictHenselianUnipotentInertiaIsogenyFactorReductionStatement` says that the descent of
semiabelian reduction to an isogeny factor with unipotent inertia
(`StrictHenselianUnipotentInertiaIsogenyFactorStatement`) follows from two statements: a
smooth connected commutative algebraic group over an algebraically closed field with a
finite-kernel homomorphism to a split semiabelian group is split semiabelian
(`FiniteKernelSplitSemiabelianStatement`), and in the situation of the descent the geometric
special identity component of the Néron model has such a homomorphism
(`StrictHenselianIsogenyFactorFiniteKernelStatement`). The module proves it.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace
open Langlands.GroupScheme

namespace Langlands.AbelianScheme

/-- Finite-kernel homomorphisms to split semiabelian groups reflect split semiabelian
structure, and the geometric special identity component of the Néron model of an isogeny
factor with unipotent inertia has a finite-kernel homomorphism to a split semiabelian group;
together these imply the descent of semiabelian reduction to the isogeny factor. -/
def StrictHenselianUnipotentInertiaIsogenyFactorReductionStatement : Prop :=
  FiniteKernelSplitSemiabelianStatement.{u} →
    StrictHenselianIsogenyFactorFiniteKernelStatement.{u} →
      StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u}

/-- Proof of the reduction. The geometric special fibre `G` of the Néron model `N` is smooth,
quasi-compact and locally of finite type over the algebraically closed field `k`, being a base
change of `N`. Its smooth relative identity component `H` exists and is geometrically
connected; it is commutative, because its inclusion in the commutative group `G` is a
monomorphism. As an open subscheme of the Noetherian scheme `G`, it is a Noetherian space,
hence quasi-compact over `k`; as a geometrically connected scheme over the one-point space
`Spec k`, it is connected. The second premise gives a finite-kernel homomorphism from `H` to
a split semiabelian group, and the first premise makes `H` split semiabelian. -/
theorem strictHenselianUnipotentInertiaIsogenyFactorReduction :
    StrictHenselianUnipotentInertiaIsogenyFactorReductionStatement.{u} := by
  intro hA hB W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ hunip J f i n hn hin L' _ _ _ _ W' _ _ _ _ _ _ _
    _ _ _ N' hN'
  let k := AlgebraicClosure (ResidueField W)
  let G := N.geometricSpecialFibre
  have : Smooth N.group.X.hom := N.property.smooth
  have : LocallyOfFiniteType N.group.X.hom := N.property.locallyOfFiniteType
  have : QuasiCompact N.group.X.hom := N.property.quasiCompact
  have hGsm : Smooth G.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : LocallyOfFiniteType G.X.hom := by
    change LocallyOfFiniteType (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  have : QuasiCompact G.X.hom := by
    change QuasiCompact (pullback.snd N.group.X.hom (geometricSpecialPoint W))
    infer_instance
  obtain ⟨H, j, hj, hHsm, hHconn⟩ := RelativeIdentityComponent.smoothExistence _ G.toGrp hGsm
  have : Mono j.hom.hom := hj.mono_hom
  have : IsCommMonObj H.X := GroupScheme.isCommMonObj_of_mono j
  let H' : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := H }
  let j' : H' ⟶ G := Additive.ofMul j
  have hj' : IsRelativeIdentityComponent G.toGrp (CommGroupScheme.groupHom j') := hj
  have : IsOpenImmersion j.hom.hom.left := hj.isOpenImmersion
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  have : NoetherianSpace H.X.left :=
    j.hom.hom.left.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  have hHqc : QuasiCompact H.X.hom := inferInstance
  have : GeometricallyConnected H.X.hom := hHconn
  have hHc : ConnectedSpace H.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := H.X.hom)
  obtain ⟨G', φ, hG', hφ⟩ := hB W L A N ℓ hℓ hunip J f i n hn hin L' W' N' hN' H' j' hj'
  exact ⟨H', j', hj', hA k H' G' hHsm hHqc hHc hG' φ hφ⟩

end Langlands.AbelianScheme
