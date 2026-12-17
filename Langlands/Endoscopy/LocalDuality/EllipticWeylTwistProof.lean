import Langlands.Endoscopy.LocalDuality.EllipticWeylTwist
import Langlands.LinearAlgebra.RootDatumEllipticDescent
import Langlands.Ngo.GoodCharacteristicProof
import Langlands.Weil.Local.SepClosedTopology
import Langlands.GroupScheme.SplitExistence.IntegralBase

/-!
# Proof of the existence of elliptic Weyl twists

The proof replaces the action by its based projection, uses the descent theorem of
`Langlands.LinearAlgebra.RootDatumEllipticDescent` to choose the image `a` of a Frobenius
lift, and corrects the based action by the ratio of two homomorphisms from the profinite
integers that send the topological generator to `a` and to the old image of Frobenius.
-/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality.EllipticWeylTwistProof

open CategoryTheory ProfiniteGrp Langlands.Weil Langlands.Weil.Local.SepClosed
open Langlands.LinearAlgebra.RootDatumEllipticDescent

universe u v

/-- The kernel of a homomorphism from the integers to a finite group, as a finite-index
normal subgroup. -/
private def finiteKernel {H : Type v} [Group H] [Finite H]
    (f : Degree →* H) : FiniteIndexNormalSubgroup Degree :=
  FiniteIndexNormalSubgroup.ofSubgroup f.ker

/-- A homomorphism from the integers to a finite group extends continuously to the profinite
integers. -/
private def liftFinite {H : Type v} [Group H] [Finite H] [TopologicalSpace H]
    (f : Degree →* H) : ProfiniteIntegers →ₜ* H where
  toFun x := QuotientGroup.lift f.ker f (by intro x hx; exact hx) (x.val (finiteKernel f))
  map_one' := map_one _
  map_mul' x y := map_mul _ _ _
  continuous_toFun := by
    let Q := (ProfiniteCompletion.diagram (GrpCat.of Degree)).obj (finiteKernel f)
    have : Finite Q := by
      change Finite (Degree ⧸ f.ker)
      infer_instance
    have : DiscreteTopology Q := inferInstance
    let π : ProfiniteIntegers →ₜ* Q :=
      ((limitCone (ProfiniteCompletion.diagram (GrpCat.of Degree))).π.app (finiteKernel f)).hom
    exact (continuous_of_discreteTopology (f := fun q : Q =>
      QuotientGroup.lift f.ker f (by intro x hx; exact hx) q)).comp π.continuous

private theorem liftFinite_eta {H : Type v} [Group H] [Finite H] [TopologicalSpace H]
    (f : Degree →* H) (n : Degree) : liftFinite f (frobenius n) = f n := rfl

/-- A homomorphism with open kernel into a discrete group is continuous. -/
theorem continuous_of_isOpen_ker {G A : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Group A] [TopologicalSpace A] [DiscreteTopology A]
    (f : G →* A) (hf : IsOpen (f.ker : Set G)) : Continuous f := by
  rw [continuous_discrete_rng]
  intro y
  by_cases hy : ∃ x, f x = y
  · obtain ⟨x, rfl⟩ := hy
    have hpre : f ⁻¹' {f x} = (fun z => x⁻¹ * z) ⁻¹' (f.ker : Set G) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        map_mul, map_inv, inv_mul_eq_one]
      exact eq_comm
    rw [hpre]
    exact hf.preimage (continuous_const.mul continuous_id)
  · push Not at hy
    have hpre : f ⁻¹' {y} = ∅ := by
      ext z
      simp [hy z]
    rw [hpre]
    exact isOpen_empty

/-- Pointwise products of continuous maps into a discrete magma are continuous. -/
theorem continuous_mul_discrete {X A : Type*} [TopologicalSpace X] [Mul A] [TopologicalSpace A]
    [DiscreteTopology A] {f g : X → A} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => f x * g x :=
  (continuous_of_discreteTopology (f := fun p : A × A => p.1 * p.2)).comp (hf.prodMk hg)

/-- Pointwise inverses of continuous maps into a discrete group are continuous. -/
theorem continuous_inv_discrete {X A : Type*} [TopologicalSpace X] [Inv A] [TopologicalSpace A]
    [DiscreteTopology A] {f : X → A} (hf : Continuous f) :
    Continuous fun x => (f x)⁻¹ :=
  (continuous_of_discreteTopology (f := fun y : A => y⁻¹)).comp hf

/-- If `w` commutes with a subgroup `H` normalized by `g`, then conjugation by powers of
`w * g` agrees with conjugation by the same powers of `g` on `H`. -/
theorem zpow_mul_conj {G : Type*} [Group G] (H : Subgroup G) (w g : G)
    (hw : ∀ h ∈ H, Commute w h) (hg : ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hg' : ∀ h ∈ H, g⁻¹ * h * g ∈ H) (n : ℤ) :
    ∀ h ∈ H, (w * g) ^ n * h * (w * g) ^ (-n) = g ^ n * h * g ^ (-n) := by
  induction n using Int.induction_on with
  | zero => intro h _; simp
  | succ n ih =>
    intro h hh
    have h1 := ih _ (hg h hh)
    have hc : w * (g * h * g⁻¹) = g * h * g⁻¹ * w := (hw _ (hg h hh)).eq
    calc (w * g) ^ ((n : ℤ) + 1) * h * (w * g) ^ (-((n : ℤ) + 1))
        = (w * g) ^ (n : ℤ) * (w * (g * h * g⁻¹) * w⁻¹) * (w * g) ^ (-(n : ℤ)) := by
          rw [zpow_add_one, show -((n : ℤ) + 1) = -1 + -(n : ℤ) by ring, zpow_add, zpow_neg_one]
          simp only [mul_inv_rev, mul_assoc]
      _ = (w * g) ^ (n : ℤ) * (g * h * g⁻¹) * (w * g) ^ (-(n : ℤ)) := by rw [hc]; group
      _ = g ^ (n : ℤ) * (g * h * g⁻¹) * g ^ (-(n : ℤ)) := h1
      _ = g ^ ((n : ℤ) + 1) * h * g ^ (-((n : ℤ) + 1)) := by group
  | pred n ih =>
    intro h hh
    have h1 := ih _ (hg' h hh)
    have hc : w * h = h * w := (hw h hh).eq
    have hc' : w⁻¹ * h * w = h := by rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel, one_mul]
    calc (w * g) ^ (-(n : ℤ) - 1) * h * (w * g) ^ (-(-(n : ℤ) - 1))
        = (w * g) ^ (-(n : ℤ)) * (g⁻¹ * (w⁻¹ * h * w) * g) * (w * g) ^ (-(-(n : ℤ))) := by
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one,
            show -(-(n : ℤ) + -1) = 1 + -(-(n : ℤ)) by ring, zpow_add, zpow_one]
          simp only [mul_inv_rev, mul_assoc]
      _ = (w * g) ^ (-(n : ℤ)) * (g⁻¹ * h * g) * (w * g) ^ (-(-(n : ℤ))) := by rw [hc']
      _ = g ^ (-(n : ℤ)) * (g⁻¹ * h * g) * g ^ (-(-(n : ℤ))) := h1
      _ = g ^ (-(n : ℤ) - 1) * h * g ^ (-(-(n : ℤ) - 1)) := by group

/-- Every continuous action of the absolute Galois group of a nonarchimedean local field on a
reduced root datum whose roots separate the coweights admits an elliptic Weyl twist. -/
theorem ellipticWeylTwist : EllipticWeylTwistStatement.{u} := by
  intro F K _ _ _ _ _ _ _ ι M N _ _ _ P hred hsep ρ hρ
  have := hred
  have : IsSepClosed K := IsSepClosure.sep_closed F
  let : TopologicalSpace (RootPairing.Aut P) := ⊥
  have : DiscreteTopology (RootPairing.Aut P) := ⟨rfl⟩
  have : Finite P.weylGroup := Langlands.Ngo.finite_weylGroup P
  have : P.weylGroup.Normal := ⟨fun n hn c => conj_mem_weylGroup c hn⟩
  obtain ⟨b⟩ := Langlands.GroupScheme.SplitExistence.nonempty_base_int P
  -- The residue degree and a Frobenius lift `φ`.
  let d := localResidueDegree F K
  have hdopen : IsOpenMap d := localResidueDegree_isOpenMap F K
  obtain ⟨φ, hφ⟩ : ∃ φ, d φ = frobenius (Multiplicative.ofAdd (1 : ℤ)) :=
    localResidueDegree_surjective F K _
  have hdc : Continuous d := d.continuous
  clear_value d
  have hfrob : ∀ m : Degree, frobenius m = (d φ) ^ (Multiplicative.toAdd m) := by
    intro m
    rw [hφ, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have hD : Dense {σ : K ≃ₐ[F] K | ∃ m : ℤ, d σ = (d φ) ^ m} := by
    have h1 : Dense (Set.range (frobenius : Degree → ProfiniteIntegers)) :=
      ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Degree)
    refine (h1.preimage hdopen).mono ?_
    rintro σ ⟨m, hm⟩
    exact ⟨Multiplicative.toAdd m, by rw [← hm, hfrob]⟩
  -- The based projection `ρ'` of the action.
  have hρc : Continuous ρ := continuous_of_isOpen_ker ρ hρ
  let ρ' : (K ≃ₐ[F] K) →* RootPairing.Aut P := (basedProj b).comp ρ
  have hρ' : ∀ σ, ρ' σ = basedProj b (ρ σ) := fun _ => rfl
  have hρ'c : Continuous ρ' :=
    (continuous_of_discreteTopology (f := fun c : RootPairing.Aut P => basedProj b c)).comp hρc
  clear_value ρ'
  -- The image `H` of inertia and the image `g` of Frobenius.
  let H : Subgroup (RootPairing.Aut P) := d.toMonoidHom.ker.map ρ'
  have hHb : H ≤ basedAutomorphisms P b := by
    intro h hh
    obtain ⟨σ, -, rfl⟩ := Subgroup.mem_map.mp hh
    rw [hρ']
    exact basedProj_mem b (ρ σ)
  obtain ⟨g, hg⟩ : ∃ g, ρ' φ = g := ⟨_, rfl⟩
  have hnorm : ∀ h ∈ H, g * h * g⁻¹ ∈ H := by
    intro h hh
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hh
    refine Subgroup.mem_map.mpr ⟨φ * σ * φ⁻¹, (MonoidHom.normal_ker _).conj_mem σ hσ φ, ?_⟩
    rw [map_mul, map_mul, map_inv, hg]
  have hnorm' : ∀ h ∈ H, g⁻¹ * h * g ∈ H := by
    intro h hh
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.mp hh
    refine Subgroup.mem_map.mpr ⟨φ⁻¹ * σ * φ, ?_, ?_⟩
    · simpa using (MonoidHom.normal_ker d.toMonoidHom).conj_mem σ hσ φ⁻¹
    · rw [map_mul, map_mul, map_inv, hg]
  -- The descent theorem chooses the new image `a = w₀ * g` of Frobenius.
  obtain ⟨w₀, hw₀W, hw₀H, hfix⟩ :=
    exists_weyl_commute_fixed_eq_zero b H hHb (fun ν hν => hsep ν hν) g
  obtain ⟨a, ha⟩ : ∃ a, w₀ * g = a := ⟨_, rfl⟩
  rw [ha] at hfix
  -- Finiteness of the orders of `g` and `a`.
  have hfinρ : (Set.range ρ').Finite := (isCompact_range hρ'c).finite_of_discrete
  have hgfin : IsOfFinOrder g := by
    refine finite_powers.mp (hfinρ.subset ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨φ ^ n, by rw [map_pow, hg]⟩
  let p := QuotientGroup.mk' P.weylGroup
  have hpa : p a = p g := by
    rw [← ha, map_mul, show p w₀ = 1 from (QuotientGroup.eq_one_iff w₀).mpr hw₀W, one_mul]
  have hgaW : ∀ n : ℤ, g ^ (-n) * a ^ n ∈ P.weylGroup := by
    intro n
    rw [← QuotientGroup.eq_one_iff]
    change p (g ^ (-n) * a ^ n) = 1
    rw [map_mul, map_zpow, map_zpow, hpa, ← zpow_add, neg_add_cancel, zpow_zero]
  have hafin : IsOfFinOrder a := by
    have hmem : a ^ orderOf g ∈ P.weylGroup := by
      rw [← QuotientGroup.eq_one_iff]
      change p (a ^ orderOf g) = 1
      rw [map_pow, hpa, ← map_pow, pow_orderOf_eq_one, map_one]
    refine IsOfFinOrder.of_pow (n := orderOf g) ?_ hgfin.orderOf_pos.ne'
    exact P.weylGroup.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨_, hmem⟩ : P.weylGroup))
  -- The homomorphisms `ua` and `ug` from the profinite integers.
  have : Finite (Subgroup.zpowers a) := hafin.finite_zpowers
  have : Finite (Subgroup.zpowers g) := hgfin.finite_zpowers
  let ua : ProfiniteIntegers →* RootPairing.Aut P := (Subgroup.zpowers a).subtype.comp
    (liftFinite (zpowersHom _ ⟨a, Subgroup.mem_zpowers a⟩)).toMonoidHom
  let ug : ProfiniteIntegers →* RootPairing.Aut P := (Subgroup.zpowers g).subtype.comp
    (liftFinite (zpowersHom _ ⟨g, Subgroup.mem_zpowers g⟩)).toMonoidHom
  have huac : Continuous ua := continuous_subtype_val.comp (liftFinite _).continuous
  have hugc : Continuous ug := continuous_subtype_val.comp (liftFinite _).continuous
  have huaφ : ua (d φ) = a := by
    rw [hφ]
    change ((zpowersHom _ ⟨a, Subgroup.mem_zpowers a⟩ (Multiplicative.ofAdd (1 : ℤ)) :
      Subgroup.zpowers a) : RootPairing.Aut P) = a
    simp [zpowersHom_apply]
  have hugφ : ug (d φ) = g := by
    rw [hφ]
    change ((zpowersHom _ ⟨g, Subgroup.mem_zpowers g⟩ (Multiplicative.ofAdd (1 : ℤ)) :
      Subgroup.zpowers g) : RootPairing.Aut P) = g
    simp [zpowersHom_apply]
  clear_value ua ug
  have hvuW : ∀ x : ProfiniteIntegers, (ug x)⁻¹ * ua x ∈ P.weylGroup := by
    intro x
    refine (ProfiniteGrp.ProfiniteCompletion.denseRange (G := GrpCat.of Degree)).induction_on
      (p := fun x => (ug x)⁻¹ * ua x ∈ P.weylGroup) x ?_ ?_
    · exact IsClosed.preimage (continuous_mul_discrete (continuous_inv_discrete hugc) huac)
        (isClosed_discrete (P.weylGroup : Set (RootPairing.Aut P)))
    · intro m
      change (ug (frobenius m))⁻¹ * ua (frobenius m) ∈ P.weylGroup
      rw [hfrob, map_zpow, map_zpow, huaφ, hugφ, ← zpow_neg]
      exact hgaW _
  -- The twisted action `π`.
  let π : (K ≃ₐ[F] K) → RootPairing.Aut P := fun σ => ρ' σ * (ug (d σ))⁻¹ * ua (d σ)
  have hπ : ∀ σ, π σ = ρ' σ * (ug (d σ))⁻¹ * ua (d σ) := fun _ => rfl
  have hπc : Continuous π :=
    continuous_mul_discrete (continuous_mul_discrete hρ'c
      (continuous_inv_discrete (hugc.comp hdc))) (huac.comp hdc)
  clear_value π
  have hπpow : ∀ (σ : K ≃ₐ[F] K) (m : ℤ), d σ = (d φ) ^ m →
      π σ = ρ' σ * g ^ (-m) * a ^ m := by
    intro σ m hσ
    rw [hπ, hσ, map_zpow, map_zpow, huaφ, hugφ, zpow_neg]
  have hHmem : ∀ (τ : K ≃ₐ[F] K) (n : ℤ), d τ = (d φ) ^ n → ρ' τ * g ^ (-n) ∈ H := by
    intro τ n hτ
    refine Subgroup.mem_map.mpr ⟨τ * φ ^ (-n), ?_, by rw [map_mul, map_zpow, hg]⟩
    rw [MonoidHom.mem_ker]
    change d (τ * φ ^ (-n)) = 1
    rw [map_mul, map_zpow, hτ, ← zpow_add, add_neg_cancel, zpow_zero]
  have hmulD : ∀ σ τ : K ≃ₐ[F] K, (∃ m : ℤ, d σ = (d φ) ^ m) →
      (∃ n : ℤ, d τ = (d φ) ^ n) → π (σ * τ) = π σ * π τ := by
    rintro σ τ ⟨m, hσ⟩ ⟨n, hτ⟩
    have hστ : d (σ * τ) = (d φ) ^ (m + n) := by rw [map_mul, hσ, hτ, zpow_add]
    rw [hπpow _ _ hστ, hπpow _ _ hσ, hπpow _ _ hτ]
    obtain ⟨h, hmem, hρτ⟩ : ∃ h ∈ H, ρ' τ = h * g ^ n :=
      ⟨_, hHmem τ n hτ, by group⟩
    have key := zpow_mul_conj H w₀ g hw₀H hnorm hnorm' m h hmem
    rw [ha] at key
    rw [map_mul, hρτ]
    calc ρ' σ * (h * g ^ n) * g ^ (-(m + n)) * a ^ (m + n)
        = ρ' σ * (g ^ (-m) * (g ^ m * h * g ^ (-m)) * a ^ m) * a ^ n := by group
      _ = ρ' σ * (g ^ (-m) * (a ^ m * h * a ^ (-m)) * a ^ m) * a ^ n := by rw [key]
      _ = ρ' σ * g ^ (-m) * a ^ m * (h * g ^ n * g ^ (-n) * a ^ n) := by group
  have hπmul : ∀ σ τ, π (σ * τ) = π σ * π τ := by
    have hext := Continuous.ext_on (hD.prod hD)
      (f := fun q : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => π (q.1 * q.2))
      (g := fun q : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => π q.1 * π q.2)
      (hπc.comp continuous_mul)
      (continuous_mul_discrete (hπc.comp continuous_fst) (hπc.comp continuous_snd))
      (fun q hq => hmulD q.1 q.2 hq.1 hq.2)
    intro σ τ
    exact congrFun hext (σ, τ)
  -- The Weyl cocycle.
  have hwW : ∀ σ, π σ * (ρ σ)⁻¹ ∈ P.weylGroup := by
    intro σ
    have h1 := basedProj_mul_inv_mem b (ρ σ)
    have h2 := conj_mem_weylGroup (ρ σ) (hvuW (d σ))
    have heq : π σ * (ρ σ)⁻¹ = (basedProj b (ρ σ) * (ρ σ)⁻¹) *
        (ρ σ * ((ug (d σ))⁻¹ * ua (d σ)) * (ρ σ)⁻¹) := by
      rw [hπ, hρ']
      group
    rw [heq]
    exact P.weylGroup.mul_mem h1 h2
  refine ⟨fun σ => ⟨π σ * (ρ σ)⁻¹, hwW σ⟩, ?_, ?_, ?_⟩
  · rw [IsLocallyConstant.iff_continuous]
    exact (continuous_mul_discrete hπc (continuous_inv_discrete hρc)).subtype_mk _
  · intro σ τ
    change π (σ * τ) * (ρ (σ * τ))⁻¹ * ρ (σ * τ) =
      (π σ * (ρ σ)⁻¹ * ρ σ) * (π τ * (ρ τ)⁻¹ * ρ τ)
    simp only [inv_mul_cancel_right]
    exact hπmul σ τ
  · intro ν hν
    have hν' : ∀ σ, (π σ).coweightEquiv ν = ν := by
      intro σ
      have h : (π σ * (ρ σ)⁻¹ * ρ σ).coweightEquiv ν = ν := hν σ
      rwa [inv_mul_cancel_right] at h
    apply hfix ν
    · intro h hh
      obtain ⟨ι', hι', rfl⟩ := Subgroup.mem_map.mp hh
      have hd1 : d ι' = 1 := hι'
      have hπι : π ι' = ρ' ι' := by
        rw [hπ, hd1, map_one, map_one, inv_one, mul_one, mul_one]
      rw [← hπι]
      exact hν' ι'
    · have hπφ : π φ = a := by
        rw [hπ, hugφ, huaφ, hg, mul_inv_cancel, one_mul]
      rw [← hπφ]
      exact hν' φ

end Langlands.Endoscopy.LocalDuality.EllipticWeylTwistProof
