import Langlands.Ngo.Local.DiscCover
import Langlands.Ngo.Local.RootDifferential
import Langlands.Ngo.CameralFactorization
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # The cameral comparison for the local regular centralizer -/

noncomputable section
set_option autoImplicit false
universe u v z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.GroupScheme.FixedWeil

variable {R B C X : Type u} [CommRing R] [CommRing B] [CommRing C]
  [Algebra R B] [Algebra R C] [AddCommGroup X] {W : Type v} [Group W]
  {ρ : W →* (B →ₐ[R] B)} {σ : W →* (C →ₐ[R] C)} {τ : W →* (X ≃ₗ[ℤ] X)}
  {G : GroupScheme (Spec (CommRingCat.of R))}

theorem TangentComparison.comp_iso {j : G.affinePointFunctor ⟶ pointFunctor ρ τ}
    (hj : TangentComparison j) (e : pointFunctor ρ τ ≅ pointFunctor σ τ) :
    TangentComparison (j ≫ e.hom) := by
  refine ⟨fun A => (ConcreteCategory.bijective_of_isIso (e.hom.app A)).1.comp (hj.1 A),
    fun p hp => ?_⟩
  have hq : map ρ τ (reduceTest R) (e.inv.app (dualTest R) p) = 1 := by
    refine (ConcreteCategory.congr_hom (e.inv.naturality (reduceTest R)) p).symm.trans ?_
    change e.inv.app _ (map σ τ (reduceTest R) p) = _
    rw [hp]
    exact map_one _
  obtain ⟨x, hx⟩ := hj.2 _ hq
  exact ⟨x, (congrArg (fun y => e.hom.app (dualTest R) y) hx).trans
    (ConcreteCategory.congr_hom (e.inv_hom_id_app (dualTest R)) p)⟩

end Langlands.GroupScheme.FixedWeil

namespace Langlands.Ngo.Local

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {ι : Type v} {X : Type u} {Y : Type z} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}

/-- Comparison on the disc with the fixed Weil group of the geometric cameral
cover. It identifies the generic fibres and the integral tangent modules. -/
def HasDiscComparison (c : toralInvariants K P →ₐ[K] PowerSeries K)
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) : Prop :=
  ∃ j : G.affinePointFunctor ⟶ FixedWeil.pointFunctor (cameralAction c) (characterAction P),
    FixedWeil.TangentComparison j ∧
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K)) j)

section

variable [Finite ι] {r : P.Base}
  (a : toralInvariants k P →ₐ[k] PowerSeries K)
  {J : GroupScheme (Spec (CommRingCat.of (toralInvariants k P)))}
  (e : affinePointFunctor J ≅ Cameral.rootFunctor k P)

private def rootMap : affinePointFunctor
    ((baseChange (Spec.map (CommRingCat.ofHom a.toRingHom))).obj J) ⟶
    FixedWeil.pointFunctor (discCoverAction a) (characterAction P) := by
  letI := a.toRingHom.toAlgebra
  exact FixedWeil.baseComparison (PowerSeries K) (toralInvariantAction k P) (characterAction P)
    (e.hom ≫ Cameral.inclusion k P)

private theorem generic_rootMap (h : GoodCharacteristic k r)
    (ha : a (rootDiscriminant k P) ≠ 0) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K))
      (rootMap a e)) := by
  let _ := a.toRingHom.toAlgebra
  apply FixedWeil.isIso_baseComparison (PowerSeries K) (toralInvariantAction k P)
    (characterAction P) (e.hom ≫ Cameral.inclusion k P) (LaurentSeries K)
  let _ : Algebra (toralInvariants k P) (LaurentSeries K) :=
    Algebra.compHom (LaurentSeries K) (algebraMap (toralInvariants k P) (PowerSeries K))
  have hu : IsUnit (algebraMap (toralInvariants k P) (LaurentSeries K) (rootDiscriminant k P)) :=
    isUnit_iff_ne_zero.mpr fun hz =>
      ha (IsFractionRing.injective (PowerSeries K) (LaurentSeries K) (hz.trans (map_zero _).symm))
  have := Cameral.isIso_inclusion h (LaurentSeries K) hu
  rw [Functor.whiskerLeft_comp]
  infer_instance

variable [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y] [P.IsReduced]

include e in
theorem hasDiscComparison_of_root (h : GoodCharacteristic k r)
    (ha : a (rootDiscriminant k P) ≠ 0) :
    HasDiscComparison (extendArc a)
      ((baseChange (Spec.map (CommRingCat.ofHom a.toRingHom))).obj J) := by
  let _ := a.toRingHom.toAlgebra
  have hj : FixedWeil.TangentComparison (rootMap a e) :=
    Cameral.tangentComparison_root (PowerSeries K) e
  have := generic_rootMap a e h ha
  refine ⟨_, hj.comp_iso (discCoverIso a h), ?_⟩
  rw [Functor.whiskerLeft_comp]
  infer_instance

end

variable {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
  (χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum)
  (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)
  (a : DiscParameter K p)

theorem pinning_lattices :
    (Module.Free ℤ (characterLattice p.torus) ∧ Module.Finite ℤ (characterLattice p.torus)) ∧
    (Module.Free ℤ (cocharacterLattice p.torus) ∧ Module.Finite ℤ (cocharacterLattice p.torus)) := by
  obtain ⟨I, _, ⟨e⟩⟩ := p.isSplitTorus
  let f : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    CommGroupScheme.isoOfGroupIso e
  let x : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr f).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let y : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) := ((cocharacterLattice.congr f).trans
    (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  exact ⟨⟨Module.Free.of_equiv x.symm, Module.Finite.equiv x.symm⟩,
    ⟨Module.Free.of_equiv y.symm, Module.Finite.equiv y.symm⟩⟩

theorem hasDiscComparison_localCentralizer
    (h : GoodCharacteristic k p.base) (ha : GenericRegular p a)
    (e : affinePointFunctor (regularCentralizer b ε) ≅ Cameral.rootFunctor k p.rootDatum) :
    HasDiscComparison (discArc p a) (localCentralizer p b ε a) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := pinning_lattices p
  have := p.isReduced
  have hd := discArc_regular p a ha
  rw [discArc_discriminant] at hd
  unfold localCentralizer
  rw [← discCoordinates_spec p a]
  exact hasDiscComparison_of_root (discCoordinates p a) e h hd

theorem hasDiscComparison_of_factorization
    (hc : CameralComparisonStatement.{u}) (hf : CameralFactorizationStatement.{u})
    (h : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε) (ha : GenericRegular p a) :
    HasDiscComparison (discArc p a) (localCentralizer p b ε a) := by
  obtain ⟨j, hj, _⟩ := hc k G p h b hb χ hχ ε hε
  obtain ⟨e, _⟩ := hf k G p h b hb χ hχ ε hε j hj
  exact hasDiscComparison_localCentralizer p b ε a h ha e

end Langlands.Ngo.Local
