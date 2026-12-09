import Langlands.AbelianScheme.PrimeToP
import Langlands.AbelianScheme.Tate.CommensurableLatticeScaling
import Langlands.AbelianScheme.Tate.MultiplicativeIndex
import Langlands.AbelianScheme.Tate.TorsionSubgroupQuotient
import Langlands.AlgebraicGeometry.FiniteEtale.InvariantSubgroupRealizationProof

/-! # Realization of commensurable prime-to-`p` Tate lattices -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.AbelianScheme.Tate

open Langlands.AlgebraicGeometry.FiniteEtale GroupScheme.Tate

variable {p : ℕ} {S : Scheme.{u}}

local notation "Away" => (fun k : ℕ => Nat.Coprime k p)

/-- The integral preimage of the lattice after multiplication by the bound. -/
private def awayPreimage (A : AbelianScheme S) (T : Over S) (n : ℕ)
    (L : AddSubgroup (Rational A T Away)) :
    AddSubgroup (Integral A T Away) where
  carrier := {x | ∃ w ∈ L, toRational A.toGrp T Away x = n • w}
  zero_mem' := ⟨0, L.zero_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨w, hw, hx⟩ ⟨z, hz, hy⟩
    exact ⟨w + z, L.add_mem hw hz, by rw [_root_.map_add, hx, hy, smul_add]⟩
  neg_mem' := by
    rintro x ⟨w, hw, hx⟩
    exact ⟨-w, L.neg_mem hw, by rw [map_neg, hx, smul_neg]⟩

private theorem evaluation_mem_map_iff (A : AbelianScheme S) (T : Over S)
    (n : Index Away) (M : AddSubgroup (Integral A T Away))
    (hM : ∀ x : Integral A T Away, n.val • x ∈ M) (x : Integral A T Away) :
    evaluation A T Away n x ∈ M.map (evaluation A T Away n) ↔ x ∈ M := by
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hz : evaluation A T Away n (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz⟩ := integral_exists_nsmul_of_evaluation_eq_zero (P := Away)
      (fun {_ _} hi hj => hi.mul_left hj) A.toGrp T n (x - y) hz
    rw [(sub_eq_iff_eq_add).mp hz.symm]
    exact M.add_mem (hM z) hy
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- The normalized rational isomorphism already exists in the prime-to-`p` category. -/
private def squareReverseIsoP [Fact p.Prime] {A B : AbelianScheme S} (n : Index Away)
    (q : A ⟶ B) (r : B ⟶ A)
    (hqr : q ≫ r = (n.val * n.val) • 𝟙 A) (hrq : r ≫ q = (n.val * n.val) • 𝟙 B) :
    CoefficientExtension.of (R := PrimeLocalIntegers p) B ≅
      CoefficientExtension.of (R := PrimeLocalIntegers p) A := by
  let u := (PrimeLocalIntegers.isUnit_natCast p n.property.2).unit
  let a : PrimeLocalIntegers p := ↑u⁻¹
  have hau : a * (n.val : PrimeLocalIntegers p) = 1 := by
    rw [← (PrimeLocalIntegers.isUnit_natCast p n.property.2).unit_spec]
    exact Units.inv_mul u
  have hscalar : (n.val * n.val : ℕ) • (a * a) = 1 := by
    rw [nsmul_eq_mul, Nat.cast_mul]
    calc
      _ = (a * (n.val : PrimeLocalIntegers p)) * (a * (n.val : PrimeLocalIntegers p)) := by ring
      _ = 1 := by rw [hau, mul_one]
  have htmul (X : AbelianScheme S) :
      (a * a) ⊗ₜ[ℤ] ((n.val * n.val) • 𝟙 X) = idP p X := by
    let f := TensorProduct.mk ℤ (PrimeLocalIntegers p) (X ⟶ X)
    calc
      _ = (n.val * n.val) • f (a * a) (𝟙 X) := map_nsmul (f (a * a)) _ _
      _ = f ((n.val * n.val) • (a * a)) (𝟙 X) :=
        (map_nsmul (f.flip (𝟙 X)) _ _).symm
      _ = _ := congrArg (fun z => f z (𝟙 X)) hscalar
  refine ⟨a ⊗ₜ[ℤ] r, a ⊗ₜ[ℤ] q, ?_, ?_⟩
  · change compP p B A B (a ⊗ₜ[ℤ] r) (a ⊗ₜ[ℤ] q) = _
    rw [compP_tmul, hrq]
    exact htmul B
  · change compP p A B A (a ⊗ₜ[ℤ] q) (a ⊗ₜ[ℤ] r) = _
    rw [compP_tmul, hqr]
    exact htmul A

private theorem squareReverseIsoP_hom [Fact p.Prime] {A B : AbelianScheme S}
    (n : Index Away) (q : A ⟶ B) (r : B ⟶ A)
    (hqr : q ≫ r = (n.val * n.val) • 𝟙 A) (hrq : r ≫ q = (n.val * n.val) • 𝟙 B) :
    homPToHom0 p B A (squareReverseIsoP n q r hqr hrq).hom =
      (squareReverseIso n.val n.property.1 q r hqr hrq).hom := by
  let u := (PrimeLocalIntegers.isUnit_natCast p n.property.2).unit
  change homPToHom0 p B A ((↑u⁻¹ : PrimeLocalIntegers p) ⊗ₜ[ℤ] r) =
    (n.val : ℚ)⁻¹ ⊗ₜ[ℤ] r
  rw [homPToHom0_tmul]
  congr 1
  have hu : (u : PrimeLocalIntegers p) = (n.val : PrimeLocalIntegers p) :=
    (PrimeLocalIntegers.isUnit_natCast p n.property.2).unit_spec
  apply eq_inv_of_mul_eq_one_left
  rw [← map_natCast (PrimeLocalIntegers.toRat p), ← hu, ← _root_.map_mul,
    Units.inv_mul, map_one]

/-- If the integral image and an invariant lattice bound each other up to multiplication
by an index prime to `p`, a finite étale quotient realizes that lattice. -/
theorem exists_primeToPLattice_realization [Fact p.Prime] [IsLocallyNoetherian S]
    [ConnectedSpace S] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (s : Spec (CommRingCat.of Ω) ⟶ S) (hs : ∀ Y : Cover S, Finite (Fiber s Y))
    (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
    (hu : ∀ n : Index Away, IsUnit (n.val : Γ(S, ⊤)))
    (hfib : ∀ (F : Finset A.X.left) (t : S), (∀ x ∈ F, A.X.hom x = t) →
      ∃ W : A.X.left.Opens, IsAffineOpen W ∧ ∀ x ∈ F, x ∈ W)
    (L : AddSubgroup (Rational A (Over.mk s) Away))
    (hL : ∀ (g : FundamentalGroup s hs) (w : Rational A (Over.mk s) Away),
      rationalMonodromy s hs htor A Away hu g w ∈ L ↔ w ∈ L)
    (n : Index Away)
    (hlower : ∀ x : Integral A (Over.mk s) Away,
      n.val • toRational A.toGrp (Over.mk s) Away x ∈ L)
    (hupper : ∀ w ∈ L, ∃ x : Integral A (Over.mk s) Away,
      toRational A.toGrp (Over.mk s) Away x = n.val • w) :
    ∃ (B : AbelianScheme S) (e : CoefficientExtension.of (R := PrimeLocalIntegers p) B ≅
        CoefficientExtension.of (R := PrimeLocalIntegers p) A),
      ∀ w : Rational A (Over.mk s) Away, w ∈ L ↔ ∃ x : Integral B (Over.mk s) Away,
        rationalHomMap (Over.mk s) Away (homPToHom0 p B A e.hom)
            (toRational B.toGrp (Over.mk s) Away x) = w := by
  let T := Over.mk s
  let hMul : ∀ ⦃i j⦄, Away i → Away j → Away (i * j) := fun {_ _} hi hj => hi.mul_left hj
  let N := indexProduct hMul n n
  let M := awayPreimage A T n.val L
  let ev := evaluation A T Away N
  let m := GroupScheme.multiplication A.toGrp (N.val : ℤ)
  let G : CommGroupScheme S := { toGrp := GroupScheme.kernel m }
  let : IsFinite G.X.hom := torsionKernel_isFinite htor A N.val N.property.1 (hu N)
  let : Etale G.X.hom := torsionKernel_etale htor A N.val N.property.1 (hu N)
  let k := kernelLevelEquiv A T N.val
  let J := (M.map ev).comap k.toAddMonoidHom
  have hforward (g : FundamentalGroup s hs) (y : Additive (T ⟶ G.X)) (hy : y ∈ J) :
      groupMonodromy s hs G.toGrp g y ∈ J := by
    change k y ∈ M.map ev at hy
    obtain ⟨x, ⟨w, hw, hx⟩, hxy⟩ := hy
    have hx' : integralMonodromy s hs htor A Away hu g x ∈ M := by
      refine ⟨rationalMonodromy s hs htor A Away hu g w, (hL g w).mpr hw, ?_⟩
      rw [toRational_monodromy, hx, map_nsmul]
    refine ⟨integralMonodromy s hs htor A Away hu g x, hx', ?_⟩
    change evaluation A T Away N (integralMonodromy s hs htor A Away hu g x) =
      k (groupMonodromy s hs G.toGrp g y)
    rw [integralMonodromy_apply, evaluation_integralMonodromyHom s hs htor A Away hu g N x]
    change levelMonodromy s hs htor A N.val N.property.1 (hu N) g (ev x) = _
    rw [hxy]
    exact levelMonodromy_kernel s hs htor A N.val N.property.1 (hu N) g y
  have hJ (g : FundamentalGroup s hs) (y : Additive (T ⟶ G.X)) :
      groupMonodromy s hs G.toGrp g y ∈ J ↔ y ∈ J := by
    refine ⟨fun hy => ?_, hforward g y⟩
    have hy' := hforward g⁻¹ _ hy
    change (groupMonodromy s hs G.toGrp g).symm (groupMonodromy s hs G.toGrp g y) ∈ J at hy'
    rwa [AddEquiv.symm_apply_apply] at hy'
  obtain ⟨H, i, hfin, het, hclosed, himage⟩ :=
    invariantSubgroupRealization S Ω s hs G J hJ
  let : IsFinite H.X.hom := hfin
  let : Etale H.X.hom := het
  let : IsClosedImmersion (CommGroupScheme.hom i) := hclosed
  let K := FiniteEtaleSubgroup.ofTorsionSubgroup A N.val H (CommGroupScheme.groupHom i)
  have hK : K.inclusion ≫ commHom (N.val • 𝟙 A) = 0 :=
    FiniteEtaleSubgroup.ofTorsionSubgroup_annihilated A N.val H (CommGroupScheme.groupHom i)
  obtain ⟨D⟩ :=
    FiniteEtaleQuotientExistence.nonempty_quotientData_of_forall_finset_fibre A hfib K
  let r := D.inverseMultiple N.val hK
  have hqr : D.q ≫ r = (n.val * n.val) • 𝟙 A := D.q_inverseMultiple _ hK
  have hrq : r ≫ D.q = (n.val * n.val) • 𝟙 D.B := D.inverseMultiple_q _ hK
  have hq : groupHom D.q ≫ groupHom r = m := by
    change groupHom (D.q ≫ r) = _
    rw [hqr, groupHom_nsmul_id]
    rfl
  have hr : groupHom r ≫ groupHom D.q = GroupScheme.multiplication D.B.toGrp (N.val : ℤ) := by
    change groupHom (r ≫ D.q) = _
    rw [hrq, groupHom_nsmul_id]
    rfl
  have hsection (x : Integral A T Away) (y : Additive (T ⟶ H.X)) :
      Additive.ofMul (y.toMul ≫ (CommGroupScheme.groupHom K.inclusion).hom.hom) =
          Additive.ofMul (ev x).toMul.val ↔
        Additive.ofMul (y.toMul ≫ (CommGroupScheme.groupHom i).hom.hom) = k.symm (ev x) := by
    rw [← k.injective.eq_iff, k.apply_symm_apply,
      ← (GroupScheme.Tate.toSection_injective A.toGrp T N.val).eq_iff]
    change _ ↔ Additive.ofMul ((y.toMul ≫ (CommGroupScheme.groupHom i).hom.hom) ≫
      (GroupScheme.kernelι m).hom.hom) = Additive.ofMul (ev x).toMul.val
    simp only [Category.assoc]
    rfl
  have hN (x : Integral A T Away) : N.val • x ∈ M := by
    refine ⟨n.val • toRational A.toGrp T Away x, hlower x, ?_⟩
    rw [map_nsmul, smul_smul]
    rfl
  have hreverse (x : Integral A T Away) :
      (∃ y : Integral D.B T Away, map T Away r y = x) ↔ x ∈ M := by
    rw [integral_exists_map_reverse_iff hMul T N _ _ hq hr,
      D.levelMap_eq_zero_iff_exists_inclusion T N.val]
    refine (exists_congr (hsection x)).trans ?_
    rw [← himage (k.symm (ev x))]
    change k (k.symm (ev x)) ∈ M.map ev ↔ x ∈ M
    rw [k.apply_symm_apply]
    exact evaluation_mem_map_iff A T N M hN x
  refine ⟨D.B, squareReverseIsoP n D.q r hqr hrq, fun w => ?_⟩
  rw [squareReverseIsoP_hom]
  have hn : (n.val : ℚ) ≠ 0 := by exact_mod_cast n.property.1.ne'
  have hcancel (z : Rational A T Away) : (n.val : ℚ)⁻¹ • n.val • z = z := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
  have hmap (y : Integral D.B T Away) :
      rationalHomMap T Away (squareReverseIso n.val n.property.1 D.q r hqr hrq).hom
          (toRational D.B.toGrp T Away y) =
        (n.val : ℚ)⁻¹ • toRational A.toGrp T Away (map T Away r y) := rfl
  constructor
  · intro hw
    obtain ⟨x, hx⟩ := hupper w hw
    obtain ⟨y, hy⟩ := (hreverse x).mpr ⟨w, hw, hx⟩
    exact ⟨y, by rw [hmap, hy, hx, hcancel]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, hrational⟩ :=
      (hreverse (map T Away r y)).mp ⟨y, rfl⟩
    rw [hmap, hrational, hcancel]
    exact hz

#print axioms evaluation_mem_map_iff
#print axioms squareReverseIsoP_hom
#print axioms exists_primeToPLattice_realization

end Langlands.AbelianScheme.Tate
