import Langlands.Endoscopy.Weighted.PinnedOrder
import Langlands.Endoscopy.Weighted.RootBoundsProof
import Langlands.GroupScheme.Reductive.GaloisPinnedTorusInversionProof
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative
import Langlands.GroupScheme.Torus.CharacterIsomorphism
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.BaseChangeReflection

/-! # The character action detects the order of a pinned automorphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField

universe u v

namespace PinnedOrder

theorem lattice_dimension {M : Type u} [AddCommGroup M] [Module.Free ℤ M]
    [Module.Finite ℤ M] {p : ℕ} (hp : p.Prime) (f : Module.End ℤ M)
    (h : f ^ p = 1) (hne : f ≠ 1) : p - 1 ≤ Module.finrank ℤ M := by
  let n := Module.finrank ℤ M
  let e := LinearMap.toMatrixAlgEquiv (Module.finBasis ℤ M)
  let emb : Matrix (Fin n) (Fin n) ℤ →+* Matrix (Fin n) (Fin n) ℚ :=
    (Int.castRingHom ℚ).mapMatrix
  have hinj : Function.Injective emb := Matrix.map_injective (Int.cast_injective (α := ℚ))
  apply Unramified.primeOrderDimension p n hp (emb (e f))
  · rw [← map_pow, ← map_pow, h, map_one, map_one]
  · rw [← map_one emb, ← map_one e]
    exact hinj.ne (e.injective.ne hne)

variable {F L : Type u} [Field F] [Field L] [Algebra F L]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "BC" => GroupScheme.baseChange (baseMap F L)

omit [IsAffineHom G.X.hom] in
private theorem reflect_id (θ : Aut G) (he : (BC).map θ.asIso.hom = 𝟙 _) : θ = 1 := by
  let b := baseMap F L
  let : Surjective b := (fieldExtension_fpqc F L).1
  let : Flat b := (fieldExtension_fpqc F L).2.1
  let : QuasiCompact b := (fieldExtension_fpqc F L).2.2
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  apply (Over.pullback b).map_injective
  change ((BC).map θ.asIso.hom).hom.hom = ((BC).map (𝟙 G)).hom.hom
  rw [he, CategoryTheory.Functor.map_id]

variable (P : SplitPinning (baseChanged F L G)) (a : P.Iso P)

private def pull : Module.End ℤ (characterLattice P.torus) :=
  (characterLattice.congr a.torusIso).symm.toIntLinearEquiv.toLinearMap

private theorem action_pow (θ : Aut G) (ha : a.groupIso = (BC).mapIso θ.asIso) (n : ℕ) :
    ∃ t : P.torus ⟶ P.torus,
      (∀ χ, (pull P a ^ n) χ = t ≫ χ) ∧
      P.inclusion ≫ (BC).map (θ ^ n).asIso.hom = CommGroupScheme.groupHom t ≫ P.inclusion ∧
      ∀ c : P.base.support, ∃ c' : P.base.support,
        Lie.targetMapLinear ((BC).map (θ ^ n).asIso.hom) (CommRingCat.of L)
          (P.pinning.rootVector c) = P.pinning.rootVector c' := by
  induction n with
  | zero =>
    refine ⟨𝟙 _, fun χ => ?_, ?_, fun c => ⟨c, ?_⟩⟩
    · rw [pow_zero, Module.End.one_apply, Category.id_comp]
    · rw [pow_zero]
      change P.inclusion ≫ (BC).map (𝟙 G) = 𝟙 _ ≫ P.inclusion
      rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    · rw [pow_zero]
      change Lie.targetMapLinear ((BC).map (𝟙 G)) _ _ = _
      rw [CategoryTheory.Functor.map_id, Lie.targetMapLinear_id, LinearMap.id_apply]
  | succ n ih =>
    obtain ⟨t, ht, hsq, hr⟩ := ih
    have hed : (BC).map (θ ^ (n + 1)).asIso.hom =
        (BC).map (θ ^ n).asIso.hom ≫ a.groupIso.hom := by
      rw [pow_succ', Aut.mul_asIso, Iso.trans_hom, Functor.map_comp, ha]
      rfl
    refine ⟨t ≫ a.torusIso.hom, fun χ => ?_, ?_, fun c => ?_⟩
    · rw [pow_succ, Module.End.mul_apply, ht, Category.assoc]
      rfl
    · rw [hed, ← Category.assoc, hsq, Category.assoc, a.square, ← Category.assoc]
      rfl
    · obtain ⟨c', hc'⟩ := hr c
      refine ⟨⟨a.indexEquiv c', (a.simple_iff c').mp c'.property⟩, ?_⟩
      rw [hed, Lie.targetMapLinear_comp, LinearMap.comp_apply, hc', a.rootVector_eq]

private theorem period_iff (θ : Aut G) (ha : a.groupIso = (BC).mapIso θ.asIso) (n : ℕ) :
    pull P a ^ n = 1 ↔ θ ^ n = 1 := by
  obtain ⟨t, ht, hsq, hr⟩ := action_pow P a θ ha n
  constructor
  · intro h
    have ht' : t = 𝟙 _ := P.isSplitTorus.hom_ext_of_characters fun χ => by
      rw [← ht, h, Module.End.one_apply, Category.id_comp]
    apply reflect_id (L := L)
    apply hom_eq_of_torus_of_rootVector P (Iso.refl _) ((BC).mapIso (θ ^ n).asIso)
    · rw [ht'] at hsq
      change P.inclusion ≫ (BC).map (θ ^ n).asIso.hom = 𝟙 _ ≫ P.inclusion at hsq
      simpa only [Category.id_comp, Category.comp_id, Functor.mapIso_hom, Iso.refl_hom] using hsq
    · intro c
      obtain ⟨c', hc'⟩ := hr c
      refine ⟨c', ?_⟩
      rw [Iso.refl_hom, Lie.targetMapLinear_id, LinearMap.id_apply]
      exact hc'
  · intro h
    rw [h] at hsq
    have ht' : t = 𝟙 _ := by
      let : Mono P.inclusion.hom.hom := P.isMaximalTorus.2.1.mono_overHom
      apply Additive.toMul.injective
      apply Grp.hom_ext
      apply (cancel_mono P.inclusion.hom.hom).mp
      change P.inclusion ≫ (BC).map (𝟙 G) = _ at hsq
      rw [CategoryTheory.Functor.map_id, Category.comp_id] at hsq
      have he := congrArg (fun f => f.hom.hom) hsq.symm
      rw [Grp.comp_hom_hom] at he
      change (CommGroupScheme.groupHom t).hom.hom ≫ P.inclusion.hom.hom =
        𝟙 _ ≫ P.inclusion.hom.hom
      rwa [Category.id_comp]
    exact LinearMap.ext fun χ => by rw [ht, ht', Category.id_comp, Module.End.one_apply]

theorem geometric_bound [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra.IsAlgebraic F L]
    (hb : WaldspurgerGroupBound F G) {I : Type u} [Finite I]
    (e : P.torus.toGrp ≅ splitTorus (Spec (CommRingCat.of L)) I) :
    WaldspurgerBound F (Nat.card I) (Module.finrank F (Additive (lieKernel G F))) := by
  let f : L →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let : Algebra L (AlgebraicClosure F) := f.toAlgebra
  let : IsScalarTower F L (AlgebraicClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  let b := baseMap F L
  let c := baseMap L (AlgebraicClosure F)
  have he : c ≫ b = toAlgebraicClosure F := by
    unfold c b baseMap toAlgebraicClosure
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq F L]
  let d : (GroupScheme.baseChange (toAlgebraicClosure F)).obj G ≅
      (GroupScheme.baseChange c).obj (baseChanged F L G) :=
    eqToIso (congrArg (fun k => (GroupScheme.baseChange k).obj G) he.symm) ≪≫
      baseChangeCompIso b c G
  let t := (GroupScheme.baseChange c).mapIso e ≪≫ splitTorus.baseChangeIso c I
  exact hb I _ (((P.isMaximalTorus.2.1.baseChange c).iso_comp t.symm).comp_iso d.symm)

end PinnedOrder

open PinnedOrder

/-- The prime bound for the split torus rules out a nontrivial order `p`
  power of the character action. -/
theorem pinnedOrder : PinnedOrderStatement.{u} := by
  intro F _ _ _ _ _ G _ hb θ hθ L _ _ _ P a ha
  classical
  obtain ⟨I, _, ⟨e⟩⟩ := P.isSplitTorus
  let eX : characterLattice P.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr (CommGroupScheme.isoOfGroupIso e)).trans
      (splitTorus.characterLatticeEquiv L I)).toIntLinearEquiv
  let : Module.Free ℤ (characterLattice P.torus) := Module.Free.of_equiv eX.symm
  let : Module.Finite ℤ (characterLattice P.torus) := Module.Finite.equiv eX.symm
  let p := residueChar F
  have hp : Nat.Prime p := residueChar_prime F
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨k, hk⟩ := hd
  have hkpos := Nat.pos_of_mul_pos_left (hk ▸ hθ.orderOf_pos : 0 < p * k)
  have hklt : k < orderOf θ := by
    rw [hk]
    exact (one_mul k).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hp.one_lt hkpos)
  have hne := mt (period_iff P a θ ha k).mp (pow_ne_one_of_lt_orderOf hkpos.ne' hklt)
  have hpow : (pull P a ^ k) ^ p = 1 := by
    rw [← pow_mul, mul_comm k, ← hk, period_iff P a θ ha, pow_orderOf_eq_one]
  have hr := lattice_dimension hp _ hpow hne
  let := Fintype.ofFinite I
  rw [eX.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at hr
  obtain ⟨eF, heF, _, _, hall⟩ := geometric_bound P hb e
  have hlt : p * eF + 1 < p := hall p hp.pos (by rwa [Nat.totient_prime hp])
  have := Nat.le_mul_of_pos_right p heF
  omega

attribute [local instance] twistedLeviTopology

/-- In particular the pinned twist of the hyperspecial Levi model meets
  the required component order condition. -/
theorem TwistedLeviModel.coprime_pinned_order
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B}
    {m : M ⟶ G} (T : TwistedLeviModel B U m) :
    (residueChar F).Coprime (orderOf T.pinning.θ) := by
  let := T.charZero
  exact pinnedOrder F G T.bound _ T.pinning.finite (LocalGalois.Separable.inertiaFixedField F)
    T.pinning.pin T.pinning.pinned T.pinning.lift

end Langlands.Endoscopy.Weighted
