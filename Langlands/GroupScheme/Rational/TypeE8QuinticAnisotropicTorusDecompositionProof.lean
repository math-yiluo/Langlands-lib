import Langlands.GroupScheme.Rational.TypeE8QuinticAnisotropicTorusDecomposition
import Langlands.GroupScheme.Rational.AnisotropicQuinticTorusSections
import Langlands.GroupScheme.Rational.AnisotropicQuinticRootSubgroup
import Langlands.GroupScheme.Reductive.TitsIndexCartanIsoComparison
import Langlands.GroupScheme.Reductive.SplitPinningExistenceProof
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.RootDatumFieldComparison
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas

/-! # The decomposition of an anisotropic quintic maximal torus in type `E_8`

Let `G` be a simply connected absolutely almost-simple group of type `E_8` over a field `F`
of characteristic zero, `L/F` a Galois extension of degree `5`, and `i : T ⟶ G` a maximal
torus anisotropic over `F` and split over `L`. This module proves
`TypeE8QuinticAnisotropicTorusDecompositionStatement`
(`typeE8QuinticAnisotropicTorusDecomposition`): the identity of `T` is a sum of composites
`T ⟶ S a ⟶ T` through the maximal tori `S a` of simply connected subgroups `D a` of type
`A_4` normalized by `T`, one for each root `a` of `T_L`. It deduces
`TypeE8QuinticAnisotropicTorusCocycleStatement`, Platonov–Rapinchuk, Proposition 6.25
(`typeE8QuinticAnisotropicTorusCocycle`).

The subgroups come from `IsRootDatumOf.exists_quinticRootOrbit_typeA4Subgroup`, which
requires a root datum of `T_L` with symmetric pairing; the symmetry is transported from the
Cartan matrix of type `E_8` of a split pinning. The sections `T ⟶ S a` come from
`AnisotropicQuinticTorusSections.exists_sum_comp_eq_id`, whose spanning hypothesis holds
because the coroots span the cocharacter lattice of a simply connected group. -/

noncomputable section

universe u v w z

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

namespace TypeE8QuinticAnisotropicTorusDecompositionProof

private local instance affineBaseChange {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    [IsAffineHom G.X.hom] : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom :=
  MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›

/-- The pairing of a reflected root with a coroot. -/
theorem pairing_reflectionPerm_left {J : Type v} {M : Type w} {N : Type z}
    [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N) (i j a : J) :
    P.pairing (P.reflectionPerm a i) j = P.pairing i j - P.pairing i a * P.pairing a j := by
  change P.toLinearMap (P.root (P.reflectionPerm a i)) (P.coroot j) = _
  rw [P.root_reflectionPerm, P.reflection_apply_root]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    RootPairing.root_coroot_eq_pairing]

/-- If the pairing of a reduced root datum is symmetric on a base, it is symmetric. -/
theorem pairing_symmetric_of_base {J : Type v} {M : Type w} {N : Type z}
    [Finite J] [AddCommGroup M] [AddCommGroup N] (P : RootDatum J M N) [P.IsReduced]
    (b : P.Base) (hsym : ∀ i ∈ b.support, ∀ j ∈ b.support, P.pairing i j = P.pairing j i)
    (i j : J) : P.pairing i j = P.pairing j i := by
  have hreflect (x y a : J) (hxy : P.pairing x y = P.pairing y x)
      (hxa : P.pairing x a = P.pairing a x) (hay : P.pairing a y = P.pairing y a) :
      P.pairing (P.reflectionPerm a x) y = P.pairing y (P.reflectionPerm a x) := by
    rw [P.pairing_reflectionPerm, pairing_reflectionPerm_left, pairing_reflectionPerm_left,
      hxy, hxa, hay, mul_comm]
  have hsimple (x : J) : ∀ y ∈ b.support, P.pairing x y = P.pairing y x := by
    refine b.induction_reflect (p := fun x => ∀ y ∈ b.support, P.pairing x y = P.pairing y x)
      x ?_ hsym ?_
    · intro x hx y hy
      rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hx y hy]
    · intro x a hx ha y hy
      exact hreflect x y a (hx y hy) (hx a ha) (hsym a ha y hy)
  refine (b.induction_reflect (p := fun x => ∀ y, P.pairing x y = P.pairing y x)
    i ?_ ?_ ?_) j
  · intro x hx y
    rw [P.pairing_reflectionPerm_self_left, P.pairing_reflectionPerm_self_right, hx y]
  · exact fun x hx y => (hsimple y x hx).symm
  · intro x a hx ha y
    exact hreflect x y a (hx y) (hsimple x a ha) (hsimple y a ha).symm

/-- The Cartan matrix of type `E_8` is symmetric. -/
theorem cartanMatrix_E8_symm (x y : Fin 8) : CartanMatrix.E 8 x y = CartanMatrix.E 8 y x := by
  revert x y
  decide

section Numbering

variable {F L : Type u} [Field F] [Field L] [Algebra F L] [Algebra.IsSeparable F L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "B" => GroupScheme.baseChange (algebraBaseMap F L)

/-- A split pinning of the base change of a group of type `E_8` to a separable extension has
its simple roots numbered with the Cartan matrix of type `E_8`. -/
theorem exists_typeE8_numbering_of_splitPinning
    (d : TitsIndexData G) (e : d.Vertex ≃ Fin 8)
    (hE : ∀ a c, d.cartan a c = CartanMatrix.E 8 (e a) (e c))
    (p : SplitPinning ((B).obj G)) :
    ∃ r : p.base.support ≃ Fin 8,
      ∀ a c, p.rootDatum.pairing a.val c.val = CartanMatrix.E 8 (r a) (r c) := by
  let E := SeparableClosure F
  let ι : L →ₐ[F] E := IsSepClosed.lift
  let : Algebra L E := ι.toRingHom.toAlgebra
  let : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun x => (ι.commutes x).symm
  let : Algebra.IsAlgebraic L E := Algebra.IsAlgebraic.tower_top (K := F) L
  let pE := p.baseChange (F := E)
  let zE := GaloisPointComparison.towerBaseChangeIso F L E G
  obtain ⟨r, hr⟩ := pE.exists_rootDatumEquiv_base_of_iso d.pinning.toSplitPinning zE
  let v : p.base.support ≃ d.Vertex :=
    (p.baseChangeSimpleEquiv (F := E)).trans (r.indexEquiv.subtypeEquiv hr)
  refine ⟨v.trans e, fun a c => ?_⟩
  have hp : d.cartan (v a) (v c) = p.rootDatum.pairing a.val c.val :=
    (r.comp (p.baseChangeRootDatumEquiv (F := E))).toHom.pairing
  exact hp.symm.trans (hE _ _)

end Numbering

end TypeE8QuinticAnisotropicTorusDecompositionProof

open TypeE8QuinticAnisotropicTorusDecompositionProof in
/-- Proof of `TypeE8QuinticAnisotropicTorusDecompositionStatement`. -/
theorem typeE8QuinticAnisotropicTorusDecomposition :
    TypeE8QuinticAnisotropicTorusDecompositionStatement.{u} := by
  intro F _ _ G _ _ d e hsc habs hCartan L _ _ _ _ hL T i hi hA hT
  let b := algebraBaseMap F L
  let BL := GroupScheme.baseChange b
  let CL := CommGroupScheme.baseChange b
  let : IsAffineHom T.X.hom := IsClosedSubgroup.isAffineHom hi.2.1
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  have hGL : IsSimplyConnected (BL.obj G) := isSimplyConnectedFieldExtension F L G hsc
  have hcr : IsConnectedReductive (BL.obj G) := hGL.isSemisimple.isConnectedReductive
  have hiL : IsMaximalTorus (T := CL.obj T) (BL.map i) :=
    (maximalTorusBaseChange F L G T i hi.1 hi.2.1).mp hi
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence L (BL.obj G) hcr (CL.obj T) hT (BL.map i) hiL
  obtain ⟨p⟩ := splitPinningExistence L (BL.obj G) hcr (CL.obj T) hT (BL.map i) hiL
  obtain ⟨r, hr⟩ := exists_typeE8_numbering_of_splitPinning d e hCartan p
  let : p.rootDatum.IsReduced := p.isReduced
  have hsymp : ∀ x y, p.rootDatum.pairing x y = p.rootDatum.pairing y x :=
    pairing_symmetric_of_base p.rootDatum p.base (fun x hx y hy => by
      rw [hr ⟨x, hx⟩ ⟨y, hy⟩, hr ⟨y, hy⟩ ⟨x, hx⟩, cartanMatrix_E8_symm])
  obtain ⟨Φ⟩ := nonempty_rootDatumEquiv_of_iso hcr hcr hT p.isSplitTorus hiL p.isMaximalTorus
    (Iso.refl _) hP p.isRootDatum
  have hsym : ∀ x y, P.pairing x y = P.pairing y x := by
    intro x y
    have h1 : p.rootDatum.pairing (Φ.indexEquiv x) (Φ.indexEquiv y) = P.pairing x y :=
      RootPairing.Hom.pairing Φ.toHom
    have h2 : p.rootDatum.pairing (Φ.indexEquiv y) (Φ.indexEquiv x) = P.pairing y x :=
      RootPairing.Hom.pairing Φ.toHom
    rw [← h1, ← h2, hsymp]
  have htop : P.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan L (BL.obj G) hGL (CL.obj T) hT (BL.map i) hiL J P hP hred
  have hex := fun a : J => hP.exists_quinticRootOrbit_typeA4Subgroup F L hL hsc i hi hA hT hsym a
  choose D j hj S θ f hlft hscD habsD hmax hsplitS hθ hsq hnorm hImage dD eD hCartanD using hex
  let : Fintype J := Fintype.ofFinite J
  have hspan : ⨆ a, LinearMap.range (RealTorusSpace.cocharacterMapInt (CL.map (θ a))) = ⊤ := by
    rw [eq_top_iff, ← htop]
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    apply Submodule.mem_iSup_of_mem a
    rw [hImage a]
    apply Submodule.subset_span
    refine ⟨1, ?_⟩
    change P.coroot (hP.galoisRootIndexAction F L i 1 a) = P.coroot a
    rw [map_one]
    rfl
  obtain ⟨s, hs⟩ := AnisotropicQuinticTorusSections.exists_sum_comp_eq_id hL T hA hT S θ hθ
    hsplitS hspan
  let φ : J ≃ Fin (Fintype.card J) := Fintype.equivFin J
  refine ⟨Fintype.card J, fun k => S (φ.symm k), fun k => θ (φ.symm k), fun k => s (φ.symm k),
    fun k => D (φ.symm k), fun k => j (φ.symm k), fun k => f (φ.symm k), ?_, fun k => ?_⟩
  · rw [← hs]
    exact Equiv.sum_comp φ.symm (fun a => s a ≫ θ a)
  · exact ⟨hj _, hsq _, hnorm _, (hj _).isAffineHom, hlft _, hscD _, habsD _, dD _, eD _,
      hCartanD _⟩

/-- Platonov–Rapinchuk, Proposition 6.25. -/
theorem typeE8QuinticAnisotropicTorusCocycle :
    TypeE8QuinticAnisotropicTorusCocycleStatement.{u} :=
  typeE8QuinticAnisotropicTorusCocycle_of_decomposition typeE8QuinticAnisotropicTorusDecomposition

end Langlands.GroupScheme
