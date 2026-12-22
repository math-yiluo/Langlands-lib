import Langlands.Ngo.PrincipalHeightProof
import Langlands.Ngo.PrincipalGradingProof
import Langlands.Geometry.Building.KPParahoricContractionProof
import Langlands.GroupScheme.Absolute.RegularCocharacterWeights
import Langlands.LinearAlgebra.RootDatumFaceHeight
import Langlands.Ngo.PinnedKostant
import Langlands.Endoscopy.Weighted.GoodPrime
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Rational.QuasiSplitAdaptedSplitTorus
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Reductive.PinningConstruction
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Rational.GenericLieWeights

/-! # Nilpotence of Lie elements contracted by a cocharacter

For a connected reductive group over a field `k` and a nonzero Lie element `X` in the span of
the positive weight spaces of a cocharacter, `ad X ^ n = 0` for an exponent `n` with
`n + 1 < ringChar k`, when the characteristic satisfies `WaldspurgerGood` at a bound on the
split rank over an algebraic closure (`exists_ad_pow_eq_zero_of_contracted`). The proof grades
the Lie algebra of a pinned split group by root height, bounds the nilpotence exponent by the
Coxeter bound of the base, and descends from a separably closed extension. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted.ContractedAdNilpotence

set_option backward.isDefEq.respectTransparency false

section Height

variable {I M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum I M N}

/-- A root positive on a dominant coweight has positive height. -/
theorem height_pos_of_root'_pos (b : P.Base) {lam : N} (hlam : ∀ i ∈ b.support, 0 ≤ P.root' i lam)
    {j : I} (hj : 0 < P.root' j lam) : 0 < b.height j := by
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg j
  · have hz : P.root j = ∑ i ∈ b.support, (f i : ℤ) • P.root i := by
      simp [hf]
    have h0 : 0 ≤ b.height j := by
      rw [RootPairing.Base.height_eq_sum hz]
      exact Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
    have hne := b.height_ne_zero j
    omega
  · exfalso
    have hz : P.root j = ∑ i ∈ b.support, (-(f i : ℤ)) • P.root i := by
      simp [hf, neg_smul, Finset.sum_neg_distrib]
    rw [LinearAlgebra.RootDatumFaceHeight.root'_eq_sum b lam _ hz] at hj
    have : ∑ i ∈ b.support, (-(f i : ℤ)) * P.root' i lam ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        mul_nonpos_of_nonpos_of_nonneg (by simp) (hlam i hi)
    omega

end Height

section Filtration

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The sum of the principal grades of degree at least `m`. -/
def principalFiltration (m : ℤ) : Submodule k (Additive (lieKernel G k)) :=
  ⨆ n : {n : ℤ // m ≤ n}, Ngo.principalGrade p n

/-- The principal grade of degree `n` lies in the filtration of every degree `m ≤ n`. -/
theorem principalGrade_le_principalFiltration {m n : ℤ} (h : m ≤ n) :
    Ngo.principalGrade p n ≤ principalFiltration p m :=
  le_iSup_of_le (f := fun n : {n : ℤ // m ≤ n} => Ngo.principalGrade p n) ⟨n, h⟩ le_rfl

/-- Bracketing with an element of positive filtration degree raises the degree. -/
theorem lie_mem_principalFiltration {m : ℤ} {x y : Additive (lieKernel G k)}
    (hx : x ∈ principalFiltration p 1) (hy : y ∈ principalFiltration p m) :
    ⁅x, y⁆ ∈ principalFiltration p (m + 1) := by
  refine Submodule.iSup_induction _
    (motive := fun x => ⁅x, y⁆ ∈ principalFiltration p (m + 1)) hx ?_ ?_ ?_
  · intro a x hx
    refine Submodule.iSup_induction _
      (motive := fun y => ⁅x, y⁆ ∈ principalFiltration p (m + 1)) hy ?_ ?_ ?_
    · intro b y hy
      have ha := a.2
      have hb := b.2
      exact principalGrade_le_principalFiltration p (by omega : m + 1 ≤ a.1 + b.1)
        (Ngo.lie_mem_principalGrade p hx hy)
    · simp
    · intro y₁ y₂ h₁ h₂
      rw [lie_add]
      exact add_mem h₁ h₂
  · simp
  · intro x₁ x₂ h₁ h₂
    rw [add_lie]
    exact add_mem h₁ h₂

/-- The filtration starting at minus the maximal height is everything. -/
theorem principalFiltration_eq_top :
    principalFiltration p (-((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ)) = ⊤ := by
  rw [eq_top_iff, ← Ngo.iSup_principalGrade p]
  refine iSup_le fun n => ?_
  by_cases h : -((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ) ≤ n
  · exact principalGrade_le_principalFiltration p h
  · rw [Ngo.principalGrade_eq_bot_of_lt_natAbs p n (by omega)]
    exact bot_le

/-- The filtration beyond the maximal height vanishes. -/
theorem principalFiltration_eq_bot :
    principalFiltration p (((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ) + 1) = ⊥ := by
  refine eq_bot_iff.mpr (iSup_le fun n => ?_)
  have hn := n.2
  rw [Ngo.principalGrade_eq_bot_of_lt_natAbs p n.1 (by omega)]

/-- Iterated brackets with an element of positive degree raise the degree. -/
theorem ad_pow_mem_principalFiltration {X : Additive (lieKernel G k)}
    (hX : X ∈ principalFiltration p 1) {m : ℤ} {y : Additive (lieKernel G k)}
    (hy : y ∈ principalFiltration p m) (j : ℕ) :
    (LieAlgebra.ad k _ X ^ j) y ∈ principalFiltration p (m + j) := by
  induction j with
  | zero => simpa using hy
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply]
    have h := lie_mem_principalFiltration p hX ih
    push_cast
    rwa [← add_assoc]

/-- An element of positive principal degree is ad-nilpotent, with an exponent
bounded by the Coxeter bound of the base. -/
theorem ad_pow_eq_zero_of_mem_principalFiltration {X : Additive (lieKernel G k)}
    (hX : X ∈ principalFiltration p 1) :
    LieAlgebra.ad k _ X ^ (2 * (Ngo.coxeterBound p.base - 1) + 1) = 0 := by
  refine LinearMap.ext fun y => ?_
  have hy : y ∈ principalFiltration p (-((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ)) := by
    rw [principalFiltration_eq_top]
    trivial
  have h := ad_pow_mem_principalFiltration p hX hy (2 * (Ngo.coxeterBound p.base - 1) + 1)
  rw [show -((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ) +
      ((2 * (Ngo.coxeterBound p.base - 1) + 1 : ℕ) : ℤ) =
      ((Ngo.coxeterBound p.base - 1 : ℕ) : ℤ) + 1 by push_cast; ring,
    principalFiltration_eq_bot, Submodule.mem_bot] at h
  simpa using h

/-- For a dominant cocharacter of the pinned torus, the positive weights of the
cocharacter lie in positive principal degree. -/
theorem cocharacterPositiveLie_le_principalFiltration (lam : cocharacterLattice p.torus)
    (hlam : ∀ i ∈ p.base.support, 0 ≤ p.rootDatum.root' i lam) :
    Geometry.Building.cocharacterPositiveLie (CommGroupScheme.groupHom lam ≫ p.inclusion) ≤
      principalFiltration p 1 := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [Geometry.Building.cocharacterPositiveLie_eq_iSup_succ,
    iSup_nat_succ_weightSpace_cocharacter p.isSplitTorus]
  refine iSup₂_le fun χ hχ => ?_
  by_cases hbot : weightSpace p.inclusion χ = ⊥
  · rw [hbot]
    exact bot_le
  have hroot : χ ∈ roots p.inclusion := by
    refine ⟨?_, hbot⟩
    rintro rfl
    simp at hχ
  rw [← p.isRootDatum.2.1] at hroot
  obtain ⟨j, rfl⟩ := hroot
  have hj : 0 < p.rootDatum.root' j lam := by
    change 0 < p.rootDatum.toLinearMap (p.rootDatum.root j) lam
    rw [p.isRootDatum.1]
    exact hχ
  exact (Ngo.rootWeightSpace_le_principalGrade p j).trans
    (principalGrade_le_principalFiltration p (height_pos_of_root'_pos p.base hlam hj))

end Filtration

section Transport

variable {I I₂ W W₂ C C₂ : Type*} [AddCommGroup W] [AddCommGroup W₂] [AddCommGroup C]
  [AddCommGroup C₂]

/-- The equivalence from a root datum to its transport along an index bijection and
lattice isomorphisms. -/
def mapEquiv (P : RootDatum I W C) (e : I ≃ I₂) (f : W ≃ₗ[ℤ] W₂) (g : C ≃ₗ[ℤ] C₂) :
    RootPairing.Equiv P (P.map e f g) where
  weightMap := f
  coweightMap := g.symm
  indexEquiv := e
  weight_coweight_transpose := by
    ext y x
    simp [RootPairing.map]
  root_weightMap := by
    ext i
    simp [RootPairing.map]
  coroot_coweightMap := by
    ext i
    simp [RootPairing.map]
  bijective_weightMap := f.bijective
  bijective_coweightMap := g.symm.bijective

/-- Transport preserves reducedness. -/
theorem isReduced_map (P : RootDatum I W C) [P.IsReduced] (e : I ≃ I₂) (f : W ≃ₗ[ℤ] W₂)
    (g : C ≃ₗ[ℤ] C₂) : (P.map e f g).IsReduced := by
  refine ⟨fun i j h => ?_⟩
  have hi : (P.map e f g).root i = f (P.root (e.symm i)) := rfl
  have hj : (P.map e f g).root j = f (P.root (e.symm j)) := rfl
  have h' : ¬ LinearIndependent ℤ ![P.root (e.symm i), P.root (e.symm j)] := by
    intro hl
    apply h
    have hm := hl.map' f.toLinearMap f.ker
    rw [hi, hj]
    convert hm using 1
    ext t
    fin_cases t <;> rfl
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) _ _ h' with h₁ | h₁
  · left
    rw [hi, hj, h₁]
  · right
    rw [hi, hj, h₁, map_neg]

/-- The Coxeter clause of `WaldspurgerGood`, for any finite reduced root datum whose
weight lattice is free of rank at most the bound. -/
theorem three_mul_coxeterBound_lt {N p : ℕ} (hg : WaldspurgerGood N p) [Finite I]
    (P : RootDatum I W C) [P.IsReduced] (b : P.Base) {n : ℕ} (hn : n ≤ N)
    (f : W ≃ₗ[ℤ] (Fin n → ℤ)) :
    3 * (Ngo.coxeterBound b - 1) < p := by
  let e := Finite.equivFin I
  let g : C ≃ₗ[ℤ] (Fin n → ℤ) :=
    P.flip.toPerfPair.trans (f.symm.dualMap.trans (Pi.basisFun ℤ (Fin n)).dualBasis.equivFun)
  have hred := isReduced_map P e f g
  have h := (hg.2.2 _ n hn (P.map e f g)).2 hred (b.map (mapEquiv P e f g))
  rwa [Ngo.coxeterBound_map] at h

end Transport

section SeparablyClosed

/-- Over a separably closed field, a nonzero Lie element contracted by a cocharacter is
ad-nilpotent with an exponent `n` such that `n + 1 < p`, for every `p` that is good for
the rank of the group in the sense of `WaldspurgerGood`. -/
theorem exists_ad_pow_eq_zero_of_isSepClosed {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {N p : ℕ} (hN : WaldspurgerGood N p)
    (hrank : splitRank G ≤ (N : ℕ∞)) (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    {X : Additive (lieKernel G K)} (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν)
    (hne : X ≠ 0) :
    ∃ n : ℕ, LieAlgebra.ad K _ X ^ n = 0 ∧ n + 1 < p := by
  classical
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨A, a, ha, ν', hν', -⟩ := exists_maximalSplitTorus_through_cocharacter ν
  have hT : IsSplitTorus A.toGrp := ha.1.1
  have hmax : IsMaximalTorus a := ha.isMaximalTorus (toriAreSplit_of_isSepClosed K)
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K G hG A hT a hmax
  let : Fintype J := Fintype.ofFinite J
  let : P.IsReduced := hred
  let lam : cocharacterLattice A := Additive.ofMul ν'
  let F := LinearAlgebra.RootDatumCoweightFace.coweightFace P lam
  have hdom := LinearAlgebra.RootDatumFaceHeight.face_dominant F
  let q : SplitPinning G :=
    { isConnectedReductive := hG
      torus := A
      inclusion := a
      isSplitTorus := hT
      isMaximalTorus := hmax
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := F.base
      pinning := RootPinning.ofRootLines a P hP F.base (splitRootLieLine K G hG A hT a hmax) }
  have hX' : X ∈ principalFiltration q 1 := by
    refine cocharacterPositiveLie_le_principalFiltration q lam hdom ?_
    have h : CommGroupScheme.groupHom lam ≫ a = ν := hν'
    change X ∈ Geometry.Building.cocharacterPositiveLie (CommGroupScheme.groupHom lam ≫ a)
    rw [h]
    exact hX
  have hd : 1 ≤ Ngo.coxeterBound q.base - 1 := by
    by_contra h
    have h0 : Ngo.coxeterBound q.base - 1 = 0 := by omega
    have hbot := principalFiltration_eq_bot q
    rw [h0, Nat.cast_zero, zero_add] at hbot
    rw [hbot, Submodule.mem_bot] at hX'
    exact hne hX'
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  have := hI
  have hcard : (Nat.card I : ℕ∞) ≤ N := (ha.1.card_le_splitRank I e).trans hrank
  have hn : Nat.card I ≤ N := by exact_mod_cast hcard
  let eC : A ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice A ≃+ (I → ℤ) :=
    (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv K I)
  let f : characterLattice A ≃ₗ[ℤ] (Fin (Nat.card I) → ℤ) :=
    eL.toIntLinearEquiv.trans (LinearEquiv.funCongrLeft ℤ ℤ (Finite.equivFin I).symm)
  have h3 : 3 * (Ngo.coxeterBound q.base - 1) < p :=
    three_mul_coxeterBound_lt hN P F.base hn f
  refine ⟨2 * (Ngo.coxeterBound q.base - 1) + 1,
    ad_pow_eq_zero_of_mem_principalFiltration q hX', ?_⟩
  have hp4 : p ≠ 4 := by
    rintro rfl
    exact absurd hN.1 (by norm_num)
  omega

/-- Over a separably closed field, a Lie element contracted by a cocharacter `ν` lies in
the sum of the root spaces of the roots positive on `lam`, for a maximal split torus `a`,
which is a maximal torus, and a cocharacter `lam` of it with `lam ≫ a = ν`. -/
theorem exists_maximalTorus_mem_iSup_roots {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    {X : Additive (lieKernel G K)} (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    ∃ (A : CommGroupScheme (Spec (CommRingCat.of K))) (a : A.toGrp ⟶ G)
      (lam : cocharacterLattice A),
      IsMaximalSplitTorus a ∧ IsMaximalTorus a ∧ CommGroupScheme.groupHom lam ≫ a = ν ∧
      X ∈ ⨆ (α : characterLattice A) (_ : α ∈ roots a) (_ : 0 < latticePairing A α lam),
        weightSpace a α := by
  let : Smooth G.X.hom := hG.smooth
  obtain ⟨A, a, ha, ν', hν', -⟩ := exists_maximalSplitTorus_through_cocharacter ν
  refine ⟨A, a, Additive.ofMul ν', ha, ha.isMaximalTorus (toriAreSplit_of_isSepClosed K),
    hν', ?_⟩
  rw [← iSup_pos_weightSpace_eq_iSup_roots, ← iSup_nat_succ_weightSpace_cocharacter ha.1.1,
    ← Geometry.Building.cocharacterPositiveLie_eq_iSup_succ]
  change X ∈ Geometry.Building.cocharacterPositiveLie (ν' ≫ a)
  rw [hν']
  exact hX

/-- Over a separably closed field, a Lie element contracted by a cocharacter lies in the sum
of the root spaces of a split maximal torus `i` with a reduced root datum `P` of `i`, whose
character lattice is free of rank at most any bound `N` on the split rank. -/
theorem exists_rootDatum_mem_iSup_rootWeightSpace {K : Type u} [Field K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {N : ℕ} (hrank : splitRank G ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    {X : Additive (lieKernel G K)} (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ G) (J : Type u)
      (P : RootDatum J (characterLattice T) (cocharacterLattice T)),
      Finite J ∧ IsSplitTorus T.toGrp ∧ IsMaximalTorus i ∧ IsRootDatumOf i P ∧ P.IsReduced ∧
      Module.Free ℤ (characterLattice T) ∧ Module.Finite ℤ (characterLattice T) ∧
      Module.finrank ℤ (characterLattice T) ≤ N ∧
      X ∈ ⨆ r : J, weightSpace i (P.root r) := by
  classical
  obtain ⟨A, a, lam, ha, hmax, -, hXA⟩ := exists_maximalTorus_mem_iSup_roots hG ν hX
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K G hG A ha.1.1 a hmax
  obtain ⟨I, hI, ⟨e⟩⟩ := ha.1.1
  have := hI
  have hcard : (Nat.card I : ℕ∞) ≤ N := (ha.1.card_le_splitRank I e).trans hrank
  have hn : Nat.card I ≤ N := by exact_mod_cast hcard
  let eC : A ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice A ≃+ (I → ℤ) :=
    (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv K I)
  let f : characterLattice A ≃ₗ[ℤ] (Fin (Nat.card I) → ℤ) :=
    eL.toIntLinearEquiv.trans (LinearEquiv.funCongrLeft ℤ ℤ (Finite.equivFin I).symm)
  have hfree : Module.Free ℤ (characterLattice A) := Module.Free.of_equiv f.symm
  have hfin : Module.Finite ℤ (characterLattice A) := Module.Finite.equiv f.symm
  refine ⟨A, a, J, P, hJ, ha.1.1, hmax, hP, hred, hfree, hfin, ?_, ?_⟩
  · rw [f.finrank_eq, Module.finrank_fin_fun]
    exact hn
  · have hle : (⨆ (α : characterLattice A) (_ : α ∈ roots a)
          (_ : 0 < latticePairing A α lam), weightSpace a α) ≤
        ⨆ r : J, weightSpace a (P.root r) := by
      refine iSup_le fun α => iSup_le fun hα => iSup_le fun _ => ?_
      rw [← hP.2.1] at hα
      obtain ⟨r, rfl⟩ := hα
      exact le_iSup (fun r : J => weightSpace a (P.root r)) r
    exact hle hXA

end SeparablyClosed

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedAffine {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
set_option maxRecDepth 13000 in
/-- Extension of scalars of tangent vectors along a field extension preserves brackets. -/
theorem kernelFieldExtension_lie {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (x y : Additive (lieKernel G k)) :
    (Lie.kernelFieldExtension (K := K) G).toAdditive ⁅x, y⁆ =
      ⁅(Lie.kernelFieldExtension (K := K) G).toAdditive x,
        (Lie.kernelFieldExtension (K := K) G).toAdditive y⁆ := by
  let e := Lie.kernelBaseChangeLinearEquiv k K G K
  let m := lieKernelMapLinear G (Algebra.ofId k K)
  change e.symm (m ⁅x, y⁆) = ⁅e.symm (m x), e.symm (m y)⁆
  apply e.injective
  unfold e m
  rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_lie,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, Lie.lieKernelMapLinear_lie]

/-- Extension of scalars intertwines the powers of `ad X` and of `ad` of the extended
vector. -/
theorem kernelFieldExtension_ad_pow_apply {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G k))
    (n : ℕ) (y : Additive (lieKernel G k)) :
    (Lie.kernelFieldExtension (K := K) G).toAdditive ((LieAlgebra.ad k _ X ^ n) y) =
      (LieAlgebra.ad K _ ((Lie.kernelFieldExtension (K := K) G).toAdditive X) ^ n)
        ((Lie.kernelFieldExtension (K := K) G).toAdditive y) := by
  induction n with
  | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
  | succ n ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      LieAlgebra.ad_apply, LieAlgebra.ad_apply, kernelFieldExtension_lie, ih]

/-- If `ad` of the extended vector is nilpotent of exponent `n`, so is `ad X`. -/
theorem ad_pow_eq_zero_of_kernelFieldExtension {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {X : Additive (lieKernel G k)} {n : ℕ}
    (h : LieAlgebra.ad K _ ((Lie.kernelFieldExtension (K := K) G).toAdditive X) ^ n = 0) :
    LieAlgebra.ad k _ X ^ n = 0 := by
  refine LinearMap.ext fun y => ?_
  have hy := kernelFieldExtension_ad_pow_apply (K := K) X n y
  rw [h, LinearMap.zero_apply,
    ← map_zero (Lie.kernelFieldExtension (K := K) G).toAdditive] at hy
  rw [LinearMap.zero_apply]
  exact Lie.kernelFieldExtension_injective (K := K) G hy

/-- Extension of scalars carries `𝔤_{>0}(ν)` into `𝔤_{>0}` of the base-changed
cocharacter. -/
theorem kernelFieldExtension_mem_cocharacterPositiveLie
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {X : Additive (lieKernel G k)} (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    (Lie.kernelFieldExtension (K := K) G).toAdditive X ∈
      Geometry.Building.cocharacterPositiveLie
        (Dynamic.baseChangeCocharacter (algebraBaseMap k K) ν) := by
  rw [Geometry.Building.cocharacterPositiveLie_eq_iSup_succ] at hX ⊢
  refine Submodule.iSup_induction _ (motive := fun x : Additive (lieKernel G k) =>
      (Lie.kernelFieldExtension (K := K) G).toAdditive x ∈
        ⨆ n : ℕ, weightSpace (Dynamic.baseChangeCocharacter (algebraBaseMap k K) ν)
          (Gm.powerHom _ (n + 1))) hX ?_ ?_ ?_
  · intro n x hx
    have h := weightSpace_baseChange_mem (K := K) G ν (Gm.powerHom _ (n + 1)) hx
    rw [Lie.schemeScalarExtension_one_tmul] at h
    have h2 := weightSpace_le_comp (Gm.commBaseChangeIso (algebraBaseMap k K)).inv
      ((GroupScheme.baseChange (algebraBaseMap k K)).map ν) _ h
    have hχ : (Gm.commBaseChangeIso (algebraBaseMap k K)).inv ≫
        characterLattice.baseChange (algebraBaseMap k K) _
          (Gm.powerHom (Spec (CommRingCat.of k)) ((n : ℤ) + 1)) =
        Gm.powerHom (Spec (CommRingCat.of K)) ((n : ℤ) + 1) := by
      apply (gmEndEquiv K).injective
      have h3 := gmEndEquiv_baseChange (algebraBaseMap k K)
        (Gm.powerHom (Spec (CommRingCat.of k)) ((n : ℤ) + 1))
      refine h3.trans ?_
      rw [Gm.powerHom_apply, Gm.powerHom_apply, gmEndEquiv_zsmul_id, gmEndEquiv_zsmul_id]
    rw [hχ] at h2
    exact Submodule.mem_iSup_of_mem n h2
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy

/-- A nonzero Lie element of a connected reductive group over `k`, contracted by a
cocharacter, is ad-nilpotent with an exponent `n` such that `n + 1 < p`, when the base change
of the group to a separably closed extension `K` is connected reductive and `p` is good in
the sense of `WaldspurgerGood` for a bound on the split rank over `K`. -/
theorem exists_ad_pow_eq_zero_of_baseChange (K : Type u) [Field K] [Algebra k K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G)
    (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    {N p : ℕ} (hN : WaldspurgerGood N p)
    (hrank : splitRank ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {X : Additive (lieKernel G k)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) (hne : X ≠ 0) :
    ∃ n : ℕ, LieAlgebra.ad k _ X ^ n = 0 ∧ n + 1 < p := by
  have : Smooth G.X.hom := hG.smooth
  have hXK := kernelFieldExtension_mem_cocharacterPositiveLie (K := K) ν hX
  have hneK : (Lie.kernelFieldExtension (K := K) G).toAdditive X ≠ 0 := by
    intro h
    apply hne
    rw [← map_zero (Lie.kernelFieldExtension (K := K) G).toAdditive] at h
    exact Lie.kernelFieldExtension_injective (K := K) G h
  obtain ⟨n, hn, hp⟩ := exists_ad_pow_eq_zero_of_isSepClosed hGK hN hrank _ hXK hneK
  exact ⟨n, ad_pow_eq_zero_of_kernelFieldExtension hn, hp⟩

/-- For a separably closed extension `K` of `k` over which `G` stays connected reductive,
the extension of scalars of a Lie element contracted by a cocharacter lies in the sum of the
root spaces of a split maximal torus of `G_K` with a reduced root datum, whose character
lattice is free of rank at most any bound `N` on the split rank of `G_K`. -/
theorem exists_rootDatum_of_baseChange (K : Type u) [Field K] [Algebra k K] [IsSepClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    {N : ℕ} (hrank : splitRank ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {X : Additive (lieKernel G k)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of K)))
      (i : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap k K)).obj G) (J : Type u)
      (P : RootDatum J (characterLattice T) (cocharacterLattice T)),
      Finite J ∧ IsSplitTorus T.toGrp ∧ IsMaximalTorus i ∧ IsRootDatumOf i P ∧ P.IsReduced ∧
      Module.Free ℤ (characterLattice T) ∧ Module.Finite ℤ (characterLattice T) ∧
      Module.finrank ℤ (characterLattice T) ≤ N ∧
      (Lie.kernelFieldExtension (K := K) G).toAdditive X ∈
        ⨆ r : J, weightSpace i (P.root r) :=
  exists_rootDatum_mem_iSup_rootWeightSpace hGK hrank _
    (kernelFieldExtension_mem_cocharacterPositiveLie (K := K) ν hX)

end BaseChange

section Contracted

/-- A nonzero Lie element of a connected reductive group over a field `k`, contracted by a
cocharacter, is ad-nilpotent with an exponent `n` such that `n + 1 < ringChar k`, when the
characteristic is good in the sense of `WaldspurgerGood` for a bound on the split rank of
the group over an algebraic closure. -/
theorem exists_ad_pow_eq_zero_of_contracted (k : Type u) [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (hG : IsConnectedReductive G) {N : ℕ} (hN : WaldspurgerGood N (ringChar k))
    (hrank : splitRank ((GroupScheme.baseChange (toAlgebraicClosure k)).obj G) ≤ (N : ℕ∞))
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {X : Additive (lieKernel G k)}
    (hX : X ∈ Geometry.Building.cocharacterPositiveLie ν) (hne : X ≠ 0) :
    ∃ n : ℕ, LieAlgebra.ad k _ X ^ n = 0 ∧ n + 1 < ringChar k :=
  exists_ad_pow_eq_zero_of_baseChange (AlgebraicClosure k) hG
    hG.baseChange_toAlgebraicClosure hN hrank ν hX hne

end Contracted

end Langlands.Endoscopy.Weighted.ContractedAdNilpotence
