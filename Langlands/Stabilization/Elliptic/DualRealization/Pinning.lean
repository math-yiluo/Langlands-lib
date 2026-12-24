import Langlands.GroupScheme.Reductive.StarActionQuasiSplitProof
import Langlands.GroupScheme.AlgebraicFundamentalGroup

/-! # Galois pinning data with base-preserving Galois action over the algebraic closure -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Stabilization.Elliptic.DualRealization

open GroupScheme GroupScheme.StarActionQuasiSplit

variable {k : Type u} [Field k]

/-- A torus over `k` splits over the algebraic closure of `k`. -/
theorem isSplitTorus_algebraicClosure (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (hT : IsTorus T.toGrp) :
    IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj T).toGrp := by
  obtain ⟨K, _, _, _, _, hsplitK⟩ := torusFiniteGaloisSplitting k T.toGrp hT
  let φ : K →ₐ[k] AlgebraicClosure k := IsAlgClosed.lift
  let c : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of K) :=
    Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hc : c ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) =
      algebraBaseMap k (AlgebraicClosure k) := by
    simp only [c, algebraBaseMap, ← Spec.map_comp]
    congr 1
    ext x
    exact φ.commutes x
  rw [← hc]
  exact IsSplitTorus.of_iso
    (GroupScheme.baseChangeCompIso (Spec.map (CommRingCat.ofHom (algebraMap k K))) c T.toGrp)
    (hsplitK.baseChange c)

/-- A quasi-split group has Galois pinning data over the algebraic closure whose torus is a
maximal torus over `k` and whose ordinary Galois action preserves the chosen base. -/
theorem exists_basedPinning {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hqs : IsQuasiSplit G) :
    ∃ d : GaloisPinningData k (AlgebraicClosure k) G, IsMaximalTorus d.inclusion ∧
      ∀ σ, d.galoisAction σ ∈ d.toSplitPinning.basedRootDatumAut := by
  have hG := hqs.isConnectedReductive
  have := hG.smooth
  obtain ⟨B, b, hb⟩ := hqs.exists_isGeometricBorelSubgroup
  obtain ⟨T, t, hj⟩ := exists_isMaximalTorus_comp_of_isGeometricBorel hG hb
  have : IsAffineHom B.X.hom := BorelFieldExtension.isAffineHom_source hb.1.isClosedSubgroup
  let E := AlgebraicClosure k
  let s := algebraBaseMap k E
  let bcG := GroupScheme.baseChange s
  have hsplit := isSplitTorus_algebraicClosure T hj.1
  have hGE := connectedReductiveFieldExtensionStatement k E G hG
  have hjE := (maximalTorusBaseChange k E G T (t ≫ b) hj.1 hj.2.1).mp hj
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence E _ hGE _ hsplit _ hjE
  have : IsAffineHom (bcG.obj G).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom s)
    infer_instance
  have : LocallyOfFiniteType (bcG.obj G).X.hom := by
    change LocallyOfFiniteType (pullback.snd G.X.hom s)
    infer_instance
  have : IsAffineHom (bcG.obj B).X.hom := by
    change IsAffineHom (pullback.snd B.X.hom s)
    infer_instance
  have hcomp : bcG.map t ≫ bcG.map b = bcG.map (t ≫ b) := (bcG.map_comp t b).symm
  obtain ⟨ν, hνreg, hrep⟩ :=
    (regularCocharacterBorel E (bcG.obj G) hGE _ (bcG.map (t ≫ b)) hsplit hjE).2.2
      (bcG.obj B) (bcG.map b) (bcG.map t) hb.2 hcomp
  have hν : ∀ a, P.root' a ν ≠ 0 := by
    intro a
    change P.toLinearMap (P.root a) ν ≠ 0
    rw [hP.1]
    exact hνreg _ (by rw [← hP.2.1]; exact Set.mem_range_self a)
  have := hred
  let base := IsRootDatumOf.regularCocharacterBase k E (P := P) ν hν
  have hpos : ∀ a, base.IsPos a ↔ P.root a ∈ roots (bcG.map t) := by
    intro a
    rw [IsRootDatumOf.regularCocharacterBase_isPos k E (t ≫ b) hP ν hν a,
      mem_roots_iff_of_isRepresentedBy_parabolic_of_comp hsplit (bcG.map b) (bcG.map t)
        (bcG.map (t ≫ b)) hcomp ν hrep hνreg]
    have hroot : P.root a ∈ roots (bcG.map (t ≫ b)) := by
      rw [← hP.2.1]
      exact Set.mem_range_self a
    exact ⟨fun h => ⟨hroot, h⟩, fun h => h.2⟩
  let d : GaloisPinningData k E G :=
    { torus := T
      inclusion := t ≫ b
      isConnectedReductive := hGE
      isSplitTorus := hsplit
      isMaximalTorus := hjE
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := base
      pinning := RootPinning.ofSplitMaximalTorus hGE hsplit _ hjE P hP base }
  refine ⟨d, hj, fun σ => ?_⟩
  intro a
  change a ∈ base.support ↔
    (IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus k E (t ≫ b) hsplit hjE.2.1 hP
      σ).indexEquiv a ∈ base.support
  rw [IsRootDatumOf.galoisRootDatumActionOfClosedSplitTorus_indexEquiv]
  exact (IsRootDatumOf.galoisRootIndexEquiv_mem_support_iff k E (t ≫ b) hP base t hpos σ a).symm

/-- A choice in the sense of the algebraic fundamental group with a prescribed maximal torus. -/
def choiceOfTorus {G : GroupScheme (Spec (CommRingCat.of k))} (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) :
    AlgebraicFundamentalGroup.Choice k G :=
  have h := simplyConnectedDerivedCoverExistence k G hG
  ⟨T, i, hi, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose,
    h.choose_spec.choose_spec.choose_spec.choose_spec⟩

end Langlands.Stabilization.Elliptic.DualRealization
