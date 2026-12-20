import Langlands.Endoscopy.Weighted.TwistCentralLifts
import Langlands.Endoscopy.Weighted.FixedNeutralPoints
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.GroupScheme.FiniteOrderStableMaximalTorusProof
import Langlands.GroupScheme.FiniteOrderFixedComponentReduction
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Rational.InfiniteFieldCenterComparisonProof
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.CharacterMapHom
import Langlands.GroupScheme.Torus.HomKernelDiagonalizable
import Langlands.GroupScheme.GaloisPointRational

/-! # Central representatives modulo the connected twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

namespace TwistCentralLifts

/-- A finitely generated abelian group `X` and a subgroup `M` admit an endomorphism `P`
killing `M` such that `e • (χ - P χ) ∈ M` for a fixed positive integer `e`: split the
projection of `X` onto the torsion-free quotient of `X ⧸ M` and use that the torsion of
`X ⧸ M` is finite. -/
theorem exists_quasiProjection {X : Type*} [AddCommGroup X] [Module.Finite ℤ X]
    (M : AddSubgroup X) :
    ∃ (e : ℕ) (P : X →+ X), 0 < e ∧ (∀ y ∈ M, P y = 0) ∧ ∀ χ, e • (χ - P χ) ∈ M := by
  classical
  let M' := M.toIntSubmodule
  let Qt := Submodule.torsion ℤ (X ⧸ M')
  let π : X →ₗ[ℤ] (X ⧸ M') ⧸ Qt := Qt.mkQ ∘ₗ M'.mkQ
  have hπ : Function.Surjective π :=
    (Submodule.mkQ_surjective Qt).comp (Submodule.mkQ_surjective M')
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ
  have hfin : Finite Qt := Module.finite_of_fg_torsion Qt (Submodule.torsion_isTorsion)
  refine ⟨Nat.card Qt, (s ∘ₗ π).toAddMonoidHom, Nat.card_pos, ?_, ?_⟩
  · intro y hy
    have : π y = 0 := by
      have h0 : M'.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero M').2 hy
      change Qt.mkQ (M'.mkQ y) = 0
      rw [h0, map_zero]
    change s (π y) = 0
    rw [this, map_zero]
  · intro χ
    have hker : π (χ - s (π χ)) = 0 := by
      rw [map_sub]
      have := LinearMap.congr_fun hs (π χ)
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
      rw [this, sub_self]
    have hmem : M'.mkQ (χ - s (π χ)) ∈ Qt := (Submodule.Quotient.mk_eq_zero Qt).1 hker
    have hzero : Nat.card Qt • M'.mkQ (χ - s (π χ)) = 0 := by
      have := card_nsmul_eq_zero' (G := Qt) (x := ⟨_, hmem⟩)
      exact congrArg Subtype.val this
    rw [← map_nsmul] at hzero
    exact (Submodule.Quotient.mk_eq_zero M').1 hzero

/-- Homomorphisms from a finitely generated abelian group to the units of an integral domain
whose values are `e`-th roots of unity form a finite set, `e > 0`. -/
theorem finite_homs_pow_eq_one {X : Type*} [AddCommGroup X] [AddGroup.FG X]
    (R : Type*) [CommRing R] [IsDomain R] (e : ℕ) (he : 0 < e) :
    Finite {φ : Multiplicative X →* Rˣ // ∀ x, φ x ^ e = 1} := by
  classical
  have : NeZero e := ⟨he.ne'⟩
  obtain ⟨_, S, -, hS⟩ := AddGroup.fg_iff'.1 ‹AddGroup.FG X›
  let g : {φ : Multiplicative X →* Rˣ // ∀ x, φ x ^ e = 1} → (S → rootsOfUnity e R) :=
    fun φ s => ⟨φ.1 (.ofAdd s), (mem_rootsOfUnity e _).2 (φ.2 _)⟩
  refine Finite.of_injective g fun φ ψ h => Subtype.ext ?_
  suffices hall : ∀ y ∈ AddSubgroup.closure (S : Set X),
      φ.1 (.ofAdd y) = ψ.1 (.ofAdd y) by
    apply MonoidHom.ext
    intro x
    exact hall x.toAdd (by rw [hS]; trivial)
  intro y hy
  induction hy using AddSubgroup.closure_induction with
  | mem y hy => exact congrArg Subtype.val (congrFun h ⟨y, by simpa using hy⟩)
  | zero => simp
  | add y z _ _ hy hz => rw [ofAdd_add, map_mul, map_mul, hy, hz]
  | neg y _ hy => rw [ofAdd_neg, map_inv, map_inv, hy]

/-- An element `c` with `c ^ e = 1`, `e > 0`, is the product of two of its powers, the first of
order dividing a number `r` prime to `p` and the second of order dividing a power of `p`. -/
theorem exists_primeTo_decomposition {Γ : Type*} [Group Γ] (c : Γ) {e p : ℕ} (hp : p.Prime)
    (he : 0 < e) (hc : c ^ e = 1) :
    ∃ (k r : ℕ) (a b : ℤ), 0 < r ∧ p.Coprime r ∧ (c ^ a) ^ r = 1 ∧ (c ^ b) ^ (p ^ k) = 1 ∧
      c = c ^ a * c ^ b := by
  have hkr : p ^ e.factorization p * (e / p ^ e.factorization p) = e :=
    Nat.ordProj_mul_ordCompl_eq_self e p
  have hcop : Nat.Coprime (p ^ e.factorization p) (e / p ^ e.factorization p) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hp he.ne')
  set k := e.factorization p
  set r := e / p ^ k
  have hbez := Nat.gcd_eq_gcd_ab (p ^ k) r
  rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
  have hce : c ^ ((p ^ k * r : ℕ) : ℤ) = 1 := by rw [hkr, zpow_natCast, hc]
  refine ⟨k, r, ((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) r, (r : ℤ) * Nat.gcdB (p ^ k) r,
    Nat.ordCompl_pos p he.ne', Nat.coprime_ordCompl hp he.ne', ?_, ?_, ?_⟩
  · rw [← zpow_natCast, ← zpow_mul,
      show ((p ^ k : ℕ) : ℤ) * Nat.gcdA (p ^ k) r * ((r : ℕ) : ℤ) =
        ((p ^ k * r : ℕ) : ℤ) * Nat.gcdA (p ^ k) r by push_cast; ring,
      zpow_mul, hce, one_zpow]
  · rw [← zpow_natCast, ← zpow_mul,
      show (r : ℤ) * Nat.gcdB (p ^ k) r * ((p ^ k : ℕ) : ℤ) =
        ((p ^ k * r : ℕ) : ℤ) * Nat.gcdB (p ^ k) r by push_cast; ring,
      zpow_mul, hce, one_zpow]
  · rw [← zpow_add, ← hbez, zpow_one]

/-- The norm `∑_{j < m} β ^ j` of an endomorphism `β` of a commutative group scheme `T`
lifting an automorphism `α` of order dividing `m` along a monomorphism `t`: it is fixed by
`β`, and on rational points fixed by `β` it is the `m`-th power map. -/
theorem exists_norm {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    (α : Aut G) {m : ℕ} (hαm : α ^ m = 1) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (t : T.toGrp ⟶ G) (β : T ⟶ T) [Mono t.hom.hom]
    (hβ : CommGroupScheme.groupHom β ≫ t = t ≫ α.asIso.hom) :
    ∃ Nm : T ⟶ T, Nm ≫ β = Nm ∧ ∀ v : rationalPoints T.toGrp,
      rationalPoints.map (CommGroupScheme.groupHom β) v = v →
        rationalPoints.map (CommGroupScheme.groupHom Nm) v = v ^ m := by
  classical
  set q : ℕ → (T ⟶ T) := fun n => (fun f => f ≫ β)^[n] (𝟙 T) with hq
  have hq0 : q 0 = 𝟙 T := rfl
  have hqsucc : ∀ n, q (n + 1) = q n ≫ β := fun n =>
    Function.iterate_succ_apply' (fun f => f ≫ β) n (𝟙 T)
  have hqi : ∀ n, CommGroupScheme.groupHom (q n) ≫ t = t ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero =>
      rw [hq0, pow_zero]
      exact (Category.id_comp t).trans (Category.comp_id t).symm
    | succ n ih =>
      rw [hqsucc, pow_succ', Aut.mul_asIso, Iso.trans_hom]
      change CommGroupScheme.groupHom (q n) ≫ CommGroupScheme.groupHom β ≫ t = _
      rw [hβ, ← Category.assoc, ih, Category.assoc]
  have hqm : q m = 𝟙 T := by
    have h := hqi m
    rw [hαm] at h
    have h' : CommGroupScheme.groupHom (q m) = 𝟙 T.toGrp := by
      apply Grp.hom_ext
      apply (cancel_mono t.hom.hom).mp
      simpa using congrArg (fun x => x.hom.hom) h
    exact h'
  set Nm : T ⟶ T := ∑ k ∈ Finset.range m, q k with hNm
  refine ⟨Nm, ?_, ?_⟩
  · have h1 : Nm ≫ β = ∑ k ∈ Finset.range m, q (k + 1) := by
      rw [hNm, Preadditive.sum_comp]
      exact Finset.sum_congr rfl fun k _ => (hqsucc k).symm
    have h2 := (Finset.sum_range_succ' q m).symm.trans (Finset.sum_range_succ q m)
    rw [hqm, hq0] at h2
    rw [h1, hNm]
    exact add_right_cancel h2
  · intro v hv
    have hqv : ∀ k, rationalPoints.map (CommGroupScheme.groupHom (q k)) v = v := by
      intro k
      induction k with
      | zero =>
        rw [hq0]
        change v ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom = v
        simp
      | succ k ih =>
        rw [hqsucc]
        change rationalPoints.map
          (CommGroupScheme.groupHom (q k) ≫ CommGroupScheme.groupHom β) v = v
        rw [FiniteOrderFixedComponent.rationalPoints_map_comp_apply, ih, hv]
    have h := map_sum (GroupScheme.evalHom T.toGrp T.toGrp (Over.mk (𝟙 _)) v) q
      (Finset.range m)
    have h' := congrArg Additive.toMul h
    rw [toMul_sum] at h'
    change rationalPoints.map (CommGroupScheme.groupHom Nm) v =
      ∏ k ∈ Finset.range m, rationalPoints.map (CommGroupScheme.groupHom (q k)) v at h'
    rw [h']
    simp [hqv]

/-- A homomorphism `φ` of `T` fixed by `β` maps the rational points of `T` into the image of
the connected fixed group: `T` is connected and `φ` composed with `t` lands in the fixed
points of `α`. -/
theorem map_mem_range_of_stable {K : Type u} [Field K] [CharZero K]
    {G D : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {α : Aut G} {i : D ⟶ G} (hi : IsConnectedFixed α i)
    {T : CommGroupScheme (Spec (CommRingCat.of K))} [ConnectedSpace T.X.left]
    (t : T.toGrp ⟶ G) (β : T ⟶ T)
    (hβ : CommGroupScheme.groupHom β ≫ t = t ≫ α.asIso.hom) (φ : T ⟶ T) (hφ : φ ≫ β = φ)
    (v : rationalPoints T.toGrp) :
    rationalPoints.map t (rationalPoints.map (CommGroupScheme.groupHom φ) v) ∈
      (rationalPoints.map i).range := by
  have hφt : (CommGroupScheme.groupHom φ ≫ t) ≫ α.asIso.hom =
      CommGroupScheme.groupHom φ ≫ t := by
    rw [Category.assoc, ← hβ, ← Category.assoc]
    change CommGroupScheme.groupHom (φ ≫ β) ≫ t = _
    rw [hφ]
  obtain ⟨d, hd⟩ := hi.exists_eq_of_connected (P := T.X)
    (CommGroupScheme.groupHom φ ≫ t).hom.hom (by rw [← Grp.comp_hom_hom, hφt]) η[T.X]
    (IsMonHom.one_hom _) v
  refine ⟨d, hd.trans ?_⟩
  rw [← FiniteOrderFixedComponent.rationalPoints_map_comp_apply]
  rfl

/-- **The geometric case.** Over an algebraically closed field of characteristic zero the
statement holds for rational points: a stable split maximal torus `T` carries every
`α`-fixed central point, an endomorphism of `T` killing the roots and the `α`-coinvariant
characters moves it into the connected fixed group up to a point of bounded finite order, and
the `p`-part of that point lies in the connected fixed group through the norm of `α`. -/
theorem core {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (hG : IsConnectedReductive G)
    (α : Aut G) (p m : ℕ) (hp : p.Prime) (hm : 0 < m) (hpm : p.Coprime m) (hαm : α ^ m = 1)
    (D : GroupScheme (Spec (CommRingCat.of K))) (i : D ⟶ G) (hi : IsConnectedFixed α i) :
    Finite (twistIsotropy (rationalPoints.map α.asIso.hom) (rationalPoints.map i).range ⧸
        (rationalPoints.map i).range.subgroupOf
          (twistIsotropy (rationalPoints.map α.asIso.hom) (rationalPoints.map i).range)) ∧
      ∀ a ∈ twistIsotropy (rationalPoints.map α.asIso.hom) (rationalPoints.map i).range,
        ∃ z ∈ twistCenter (rationalPoints.map α.asIso.hom),
          (∃ r : ℕ, 0 < r ∧ p.Coprime r ∧ z ^ r = 1) ∧
            z⁻¹ * a ∈ (rationalPoints.map i).range := by
  classical
  have : Smooth G.X.hom := hG.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨T, t, β, ht, hβ⟩ := finiteOrderStableMaximalTorus K G α m hm hαm
  have hT : IsSplitTorus T.toGrp := toriAreSplit_of_isSepClosed K T.toGrp ht.1
  have : ConnectedSpace T.X.left := ht.1.connectedSpace
  have : Mono t.hom.hom := ht.2.1.mono_overHom
  have : Module.Finite ℤ (characterLattice T) := hT.finite_characterLattice
  have : AddGroup.FG (characterLattice T) := Module.Finite.iff_addGroup_fg.1 inferInstance
  set N := (rationalPoints.map i).range with hN
  set τ := rationalPoints.map α.asIso.hom with hτ
  let U : Over (Spec (CommRingCat.of K)) := Over.mk (𝟙 _)
  have pc_inj : Function.Injective (characterLattice.pointCharacters T U) :=
    (characterLattice.pointCharacters_bijective T hT U).1
  have pc_map : ∀ (f : T ⟶ T) (v : rationalPoints T.toGrp) (χ : characterLattice T),
      characterLattice.pointCharacters T U (rationalPoints.map (CommGroupScheme.groupHom f) v)
          (.ofAdd χ) =
        characterLattice.pointCharacters T U v
          (.ofAdd (characterLattice.comapHom (CommGroupScheme.groupHom f) χ)) :=
    fun f v χ => characterLattice.pointCharacters_comp_hom _ U v χ
  -- the subgroup generated by the roots and the coinvariant characters
  let B := characterLattice.comapHom (CommGroupScheme.groupHom β)
  let M0 : AddSubgroup (characterLattice T) :=
    AddSubgroup.closure (roots t) ⊔ (B - AddMonoidHom.id _).range
  obtain ⟨e, P, he, hPM, hPe⟩ := exists_quasiProjection M0
  let ψ : T ⟶ T := hT.homOfCharacterMap P
  have hψχ : ∀ χ, characterLattice.comapHom (CommGroupScheme.groupHom ψ) χ = P χ :=
    fun χ => hT.homOfCharacterMap_comp P χ
  have hBχ : ∀ χ, B χ - χ ∈ M0 := fun χ =>
    AddSubgroup.mem_sup_right (AddMonoidHom.mem_range.2 ⟨χ, by simp⟩)
  have hψβ : ψ ≫ β = ψ := by
    apply hT.hom_ext_of_characters
    intro χ
    rw [Category.assoc]
    change hT.homOfCharacterMap P ≫ B χ = hT.homOfCharacterMap P ≫ χ
    rw [hT.homOfCharacterMap_comp, hT.homOfCharacterMap_comp]
    have := hPM _ (hBχ χ)
    rw [map_sub] at this
    exact sub_eq_zero.1 this
  -- every fixed central point is a point of `T` of bounded order times a point of `N`
  have hdecomp : ∀ z ∈ twistCenter τ, ∃ y : rationalPoints T.toGrp,
      y ^ e = 1 ∧ rationalPoints.map (CommGroupScheme.groupHom β) y = y ∧
        rationalPoints.map t y ∈ twistCenter τ ∧ (rationalPoints.map t y)⁻¹ * z ∈ N := by
    intro z hz
    obtain ⟨hzc, hzτ⟩ := Subgroup.mem_inf.1 hz
    have hzc' : z ∈ (center G).carrier U := by
      have h := infiniteFieldCenterComparison K G hG
      change z ∈ schemeCenterPoints G
      rw [h]
      exact hzc
    obtain ⟨x, hxz, hxroots⟩ := (splitRootKernelCenter K G T t hG hT ht U z).1 hzc'
    have hxβ : rationalPoints.map (CommGroupScheme.groupHom β) x = x := by
      apply (cancel_mono t.hom.hom).mp
      have h1 := congrArg (fun f => x ≫ f.hom.hom) hβ
      simp only [Grp.comp_hom_hom] at h1
      rw [rationalPoints.map_apply, Category.assoc, h1, ← Category.assoc, hxz]
      exact hzτ
    have hx_ker : ∀ χ ∈ M0, characterLattice.pointCharacters T U x (.ofAdd χ) = 1 := by
      intro χ hχ
      obtain ⟨χ₁, h₁, χ₂, h₂, rfl⟩ := AddSubgroup.mem_sup.1 hχ
      clear hχ
      rw [ofAdd_add, map_mul]
      have e₁ : characterLattice.pointCharacters T U x (.ofAdd χ₁) = 1 := by
        induction h₁ using AddSubgroup.closure_induction with
        | mem a ha => exact hxroots a ha
        | zero => simp
        | add a b _ _ ha hb => rw [ofAdd_add, map_mul, ha, hb, mul_one]
        | neg a _ ha => rw [ofAdd_neg, map_inv, ha, inv_one]
      obtain ⟨χ', rfl⟩ := AddMonoidHom.mem_range.1 h₂
      rw [e₁, one_mul, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, ofAdd_sub, map_div,
        div_eq_one]
      have := pc_map β x χ'
      rw [hxβ] at this
      exact this.symm
    obtain ⟨w, hw⟩ : ∃ w, w = rationalPoints.map (CommGroupScheme.groupHom ψ) x := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = x * w⁻¹ := ⟨_, rfl⟩
    have hpcy : ∀ χ, characterLattice.pointCharacters T U y (.ofAdd χ) =
        characterLattice.pointCharacters T U x (.ofAdd (χ - P χ)) := by
      intro χ
      rw [hy, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.inv_apply, hw, pc_map, hψχ,
        ofAdd_sub, map_div, div_eq_mul_inv]
    have hye : y ^ e = 1 := by
      apply pc_inj
      rw [map_pow, map_one]
      apply MonoidHom.ext
      intro χ
      rw [MonoidHom.pow_apply, MonoidHom.one_apply]
      change (characterLattice.pointCharacters T U y (.ofAdd χ.toAdd)) ^ e = 1
      rw [hpcy, ← map_pow, ← ofAdd_nsmul]
      exact hx_ker _ (hPe χ.toAdd)
    have hyroots : ∀ a ∈ roots t, characterLattice.pointCharacters T U y (.ofAdd a) = 1 := by
      intro a ha
      rw [hpcy, hPM a (AddSubgroup.mem_sup_left (AddSubgroup.subset_closure ha)), sub_zero]
      exact hxroots a ha
    have hwβ : rationalPoints.map (CommGroupScheme.groupHom β) w = w := by
      rw [hw, ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply]
      change rationalPoints.map (CommGroupScheme.groupHom (ψ ≫ β)) x = _
      rw [hψβ]
    have hyβ : rationalPoints.map (CommGroupScheme.groupHom β) y = y := by
      rw [hy, map_mul, map_inv, hxβ, hwβ]
    have hyc : rationalPoints.map t y ∈ twistCenter τ := by
      refine Subgroup.mem_inf.2 ⟨?_, ?_⟩
      · have h := (splitRootKernelCenter K G T t hG hT ht U (rationalPoints.map t y)).2
          ⟨y, rfl, hyroots⟩
        have hcmp := infiniteFieldCenterComparison K G hG
        change rationalPoints.map t y ∈ schemeCenterPoints G at h
        rw [hcmp] at h
        exact h
      · change τ (rationalPoints.map t y) = rationalPoints.map t y
        rw [hτ, ← FiniteOrderFixedComponent.rationalPoints_map_comp_apply, ← hβ,
          FiniteOrderFixedComponent.rationalPoints_map_comp_apply, hyβ]
    have hz : z = rationalPoints.map t y * rationalPoints.map t w := by
      rw [← map_mul, hy, inv_mul_cancel_right]
      exact hxz.symm
    refine ⟨y, hye, hyβ, hyc, ?_⟩
    rw [hz, inv_mul_cancel_left, hw]
    exact map_mem_range_of_stable hi t β hβ ψ hψβ x
  -- fixed points of `T` of `p`-power order map into `N`
  obtain ⟨Nm, hNmβ, hNm⟩ := exists_norm α hαm t β hβ
  have hfixed_mem : ∀ v : rationalPoints T.toGrp,
      rationalPoints.map (CommGroupScheme.groupHom β) v = v →
        ∀ k : ℕ, Nat.Coprime (p ^ k) m → v ^ (p ^ k) = 1 → rationalPoints.map t v ∈ N := by
    intro v hv k hk hvk
    refine FiniteOrderFixedComponent.mem_of_pow_mem_of_pow_mem N hk ?_ ?_
    · rw [← map_pow, hvk, map_one]
      exact N.one_mem
    · rw [← map_pow, ← hNm v hv]
      exact map_mem_range_of_stable hi t β hβ Nm hNmβ v
  -- the isotropy group is the product of the fixed centre and `N`
  have hnormal : (twistCenter τ).Normal := ⟨fun n hn g => by
    have hc := Subgroup.mem_center_iff.1 (Subgroup.mem_inf.1 hn).1 g
    rw [hc, mul_inv_cancel_right]
    exact hn⟩
  have hlift : ∀ a ∈ twistIsotropy τ N, ∃ y : rationalPoints T.toGrp, y ^ e = 1 ∧
      rationalPoints.map (CommGroupScheme.groupHom β) y = y ∧
        rationalPoints.map t y ∈ twistCenter τ ∧ (rationalPoints.map t y)⁻¹ * a ∈ N := by
    intro a ha
    have ha' : a ∈ ((twistCenter τ ⊔ N : Subgroup (rationalPoints G)) : Set _) := ha
    rw [Subgroup.normal_mul] at ha'
    obtain ⟨z, hz, n, hn, rfl⟩ := ha'
    obtain ⟨y, hye, hyβ, hyc, hyz⟩ := hdecomp z hz
    exact ⟨y, hye, hyβ, hyc, by rw [← mul_assoc]; exact N.mul_mem hyz hn⟩
  refine ⟨?_, ?_⟩
  · -- finiteness: every class is represented by the image of a point of `T` of order `e`
    let Y := {y : rationalPoints T.toGrp // y ^ e = 1 ∧ rationalPoints.map t y ∈ twistCenter τ}
    let ιK := (Scheme.ΓSpecIso (CommRingCat.of K)).hom.hom
    have hι : Function.Injective ιK :=
      ((ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).hom)).1
    have hfinY : Finite Y := by
      have := finite_homs_pow_eq_one (X := characterLattice T) K e he
      refine Finite.of_injective
        (fun y : Y => (⟨(Units.map ιK.toMonoidHom).comp
          (characterLattice.pointCharacters T U y.1), fun χ => by
            rw [MonoidHom.comp_apply, ← map_pow, ← MonoidHom.pow_apply, ← map_pow, y.2.1,
              map_one, MonoidHom.one_apply, map_one]⟩ :
          {φ : Multiplicative (characterLattice T) →* Kˣ // ∀ x, φ x ^ e = 1})) ?_
      intro y₁ y₂ h
      apply Subtype.ext
      apply pc_inj
      apply MonoidHom.ext
      intro χ
      have h' := congrArg (fun φ => φ.1 χ) h
      simp only [MonoidHom.comp_apply] at h'
      exact Units.map_injective hι h'
    let I := twistIsotropy τ N
    refine Finite.of_surjective
      (fun y : Y => (QuotientGroup.mk (⟨rationalPoints.map t y.1,
        (le_sup_left : twistCenter τ ≤ twistCenter τ ⊔ N) y.2.2⟩ : I) :
          I ⧸ N.subgroupOf I)) ?_
    intro q
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, hye, -, hyc, hya⟩ := hlift a.1 a.2
    refine ⟨⟨y, hye, hyc⟩, ?_⟩
    apply QuotientGroup.eq.2
    rw [Subgroup.mem_subgroupOf]
    exact hya
  · intro a ha
    obtain ⟨y, hye, hyβ, hyc, hya⟩ := hlift a ha
    obtain ⟨k, r, a₁, b₁, hr, hpr, hra, hpb, hyab⟩ := exists_primeTo_decomposition y hp he hye
    refine ⟨rationalPoints.map t (y ^ a₁), ?_, ⟨r, hr, hpr, ?_⟩, ?_⟩
    · rw [map_zpow]
      exact Subgroup.zpow_mem _ hyc a₁
    · rw [← map_pow, hra, map_one]
    · have hub : rationalPoints.map (CommGroupScheme.groupHom β) (y ^ b₁) = y ^ b₁ := by
        rw [map_zpow, hyβ]
      have hu := hfixed_mem (y ^ b₁) hub k (Nat.Coprime.pow_left k hpm) hpb
      have hsplit : rationalPoints.map t y =
          rationalPoints.map t (y ^ a₁) * rationalPoints.map t (y ^ b₁) := by
        rw [← map_mul, ← hyab]
      have heq : (rationalPoints.map t (y ^ a₁))⁻¹ * a =
          rationalPoints.map t (y ^ b₁) * ((rationalPoints.map t y)⁻¹ * a) := by
        rw [hsplit, mul_inv_rev]
        group
      rw [heq]
      exact N.mul_mem hu hya

/-- The conclusion of the statement is invariant under a group isomorphism `e` intertwining
the twisted actions and carrying one image subgroup onto the other. -/
theorem transport {H₁ H₂ : Type*} [Group H₁] [Group H₂] (e : H₁ ≃* H₂) (τ₁ : H₁ →* H₁)
    (τ₂ : H₂ →* H₂) (hτ : ∀ x, τ₂ (e x) = e (τ₁ x)) (N₁ : Subgroup H₁) (N₂ : Subgroup H₂)
    (hN : N₂ = N₁.map e.toMonoidHom) (p : ℕ)
    (h : Finite (twistIsotropy τ₁ N₁ ⧸ N₁.subgroupOf (twistIsotropy τ₁ N₁)) ∧
      ∀ a ∈ twistIsotropy τ₁ N₁, ∃ z ∈ twistCenter τ₁,
        (∃ r : ℕ, 0 < r ∧ p.Coprime r ∧ z ^ r = 1) ∧ z⁻¹ * a ∈ N₁) :
    Finite (twistIsotropy τ₂ N₂ ⧸ N₂.subgroupOf (twistIsotropy τ₂ N₂)) ∧
      ∀ a ∈ twistIsotropy τ₂ N₂, ∃ z ∈ twistCenter τ₂,
        (∃ r : ℕ, 0 < r ∧ p.Coprime r ∧ z ^ r = 1) ∧ z⁻¹ * a ∈ N₂ := by
  have hcenter : ∀ y, e y ∈ Subgroup.center H₂ ↔ y ∈ Subgroup.center H₁ := by
    intro y
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro hy g
      apply e.injective
      rw [map_mul, map_mul, hy]
    · intro hy g
      obtain ⟨g, rfl⟩ := e.surjective g
      rw [← map_mul, ← map_mul, hy]
  have hfix : ∀ y, e y ∈ τ₂.eqLocus (MonoidHom.id H₂) ↔ y ∈ τ₁.eqLocus (MonoidHom.id H₁) := by
    intro y
    change τ₂ (e y) = e y ↔ τ₁ y = y
    rw [hτ, e.injective.eq_iff]
  have hC : ∀ y, e y ∈ twistCenter τ₂ ↔ y ∈ twistCenter τ₁ := fun y => by
    rw [twistCenter, twistCenter, Subgroup.mem_inf, Subgroup.mem_inf, hcenter, hfix]
  have hNmem : ∀ y, e y ∈ N₂ ↔ y ∈ N₁ := by
    intro y
    rw [hN, Subgroup.mem_map_equiv, e.symm_apply_apply]
  have hCmap : twistCenter τ₂ = (twistCenter τ₁).map e.toMonoidHom := by
    ext x
    rw [Subgroup.mem_map_equiv, ← hC, e.apply_symm_apply]
  have hImap : twistIsotropy τ₂ N₂ = (twistIsotropy τ₁ N₁).map e.toMonoidHom := by
    rw [twistIsotropy, twistIsotropy, Subgroup.map_sup, ← hCmap, ← hN]
  have hI : ∀ y, e y ∈ twistIsotropy τ₂ N₂ ↔ y ∈ twistIsotropy τ₁ N₁ := by
    intro y
    rw [hImap, Subgroup.mem_map_equiv, e.symm_apply_apply]
  obtain ⟨hfin, hlift⟩ := h
  refine ⟨?_, ?_⟩
  · let φ : twistIsotropy τ₁ N₁ → twistIsotropy τ₂ N₂ := fun x => ⟨e x, (hI x).2 x.2⟩
    have hrel : ∀ a b : twistIsotropy τ₁ N₁, a⁻¹ * b ∈ N₁.subgroupOf (twistIsotropy τ₁ N₁) →
        (φ a)⁻¹ * φ b ∈ N₂.subgroupOf (twistIsotropy τ₂ N₂) := by
      intro a b hab
      apply Subgroup.mem_subgroupOf.2
      have := (hNmem _).2 (Subgroup.mem_subgroupOf.1 hab)
      simpa [φ] using this
    let f : twistIsotropy τ₁ N₁ ⧸ N₁.subgroupOf (twistIsotropy τ₁ N₁) →
        twistIsotropy τ₂ N₂ ⧸ N₂.subgroupOf (twistIsotropy τ₂ N₂) :=
      Quotient.map' φ fun a b hab =>
        QuotientGroup.leftRel_apply.2 (hrel a b (QuotientGroup.leftRel_apply.1 hab))
    refine Finite.of_surjective f ?_
    · intro q
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
      have ha : e.symm a ∈ twistIsotropy τ₁ N₁ :=
        (hI _).1 (by rw [e.apply_symm_apply]; exact a.2)
      refine ⟨QuotientGroup.mk ⟨e.symm a, ha⟩, ?_⟩
      have hφ : φ ⟨e.symm a, ha⟩ = a := Subtype.ext (e.apply_symm_apply a)
      exact congrArg (QuotientGroup.mk (s := N₂.subgroupOf (twistIsotropy τ₂ N₂))) hφ
  · intro a ha
    obtain ⟨z, hz, ⟨r, hr, hpr, hzr⟩, hza⟩ :=
      hlift (e.symm a) ((hI _).1 (by rw [e.apply_symm_apply]; exact ha))
    refine ⟨e z, (hC z).2 hz, ⟨r, hr, hpr, by rw [← map_pow, hzr, map_one]⟩, ?_⟩
    have hza' : (e z)⁻¹ * a = e (z⁻¹ * e.symm a) := by
      rw [map_mul, map_inv, e.apply_symm_apply]
    rw [hza']
    exact (hNmem _).2 hza

end TwistCentralLifts

open TwistCentralLifts in
/-- Every class of the geometric isotropy group `I_η = Z^θ · M_η` modulo the image of the
connected twisted centralizer has a central `θ`-fixed representative of order prime to `p`,
and there are finitely many classes. -/
theorem twistCentralLifts : TwistCentralLiftsStatement.{u} := by
  intro F _ _ G hG α p m hp hm hpm hαm D i hi A N τ I
  let K := SeparableClosure F
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let b := GaloisPointComparison.baseMap F K
  have hGK := hG.baseChange_fieldPoint b
  let αK := (GroupScheme.baseChange b).mapAut G α
  have hαK : αK ^ m = 1 := by
    change (GroupScheme.baseChange b).mapAut G α ^ m = 1
    rw [← map_pow, hαm, map_one]
  have hiK := hi.baseChange b
  have hcore := core _ hGK αK p m hp hm hpm hαK _ _ hiK
  let eG := GaloisPointComparison.baseChangeCoeffEquiv F K G
  let eD := GaloisPointComparison.baseChangeCoeffEquiv F K D
  refine transport eG _ τ (fun x => ?_) _ N ?_ p hcore
  · exact (GaloisPointComparison.baseChangeCoeffEquiv_map F K α.asIso.hom x).symm
  · ext x
    rw [Subgroup.mem_map_equiv]
    constructor
    · rintro ⟨d, rfl⟩
      refine ⟨eD.symm d, ?_⟩
      apply eG.injective
      rw [eG.apply_symm_apply]
      change GaloisPointComparison.baseChangeCoeffEquiv F K G
        (rationalPoints.map ((GroupScheme.baseChange b).map i) (eD.symm d)) = _
      rw [GaloisPointComparison.baseChangeCoeffEquiv_map, eD.apply_symm_apply]
    · rintro ⟨dK, hdK⟩
      refine ⟨eD dK, ?_⟩
      change D.affinePointsTarget i A (GaloisPointComparison.baseChangeCoeffEquiv F K D dK) = x
      rw [← GaloisPointComparison.baseChangeCoeffEquiv_map, hdK, eG.apply_symm_apply]


end Langlands.Endoscopy.Weighted
