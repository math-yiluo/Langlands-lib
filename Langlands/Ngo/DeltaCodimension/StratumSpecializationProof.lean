import Langlands.Ngo.DeltaCodimension.StratumClosure
import Langlands.Ngo.DeltaCodimension.GeneratorExtensionProof
import Langlands.Ngo.DeltaCodimension.ToralOrbitIntegralProof
import Langlands.Ngo.ToralGrading

/-! # Specializing twisted Cartan lifts at fixed discriminant order -/

set_option autoImplicit false
noncomputable section

universe u v t i x y

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation
open scoped TensorProduct

variable {k K L : Type*} [Field k] [Field K] [Field L]
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

private theorem expand_unit_leading {R : ValuationSubring K} {d : ℕ} {s : PowerSeries K}
    (h : UnitLeadingTerm R d s) (e : ℕ) (he : e ≠ 0) :
    UnitLeadingTerm R (e * d) (PowerSeries.expand e he s) := by
  refine ⟨?_, by rw [PowerSeries.coeff_expand_mul]; exact h.2⟩
  intro n hn
  by_cases hdiv : e ∣ n
  · obtain ⟨j, rfl⟩ := hdiv
    rw [PowerSeries.coeff_expand_mul]
    exact h.1 j (lt_of_mul_lt_mul_left hn (Nat.zero_le _))
  · exact PowerSeries.coeff_expand_of_not_dvd _ _ _ hdiv

/-- In the first possible degree the coefficient of the product factors, even
if one of the individual coefficients vanishes. -/
private theorem prod_coeff_at_sum {A : Type*} [CommRing A] [Fintype ι]
    (s : ι → PowerSeries A) (m : ι → ℕ)
    (hs : ∀ i j, j < m i → PowerSeries.coeff j (s i) = 0) :
    PowerSeries.coeff (∑ i, m i) (∏ i, s i) = ∏ i, PowerSeries.coeff (m i) (s i) := by
  choose q hq using fun i => PowerSeries.X_pow_dvd_iff.mpr (hs i)
  simp_rw [hq]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  simp only [PowerSeries.coeff_X_pow_mul', le_refl, ite_true, tsub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_prod]

/-- A unit leading coefficient of the product prevents any individual order
from increasing under a field-valued specialization. -/
private theorem specialize_orders [Fintype ι] {R : ValuationSubring K} (ψ : R →+* L)
    (s : ι → PowerSeries R) (m : ι → ℕ) (d : ℕ)
    (hs : ∀ i, (∀ j < m i, R.subtype (PowerSeries.coeff j (s i)) = 0) ∧
      R.subtype (PowerSeries.coeff (m i) (s i)) ≠ 0)
    (hd : UnitLeadingTerm R d (PowerSeries.map R.subtype (∏ i, s i))) :
    ∀ i, (∀ j < m i, ψ (PowerSeries.coeff j (s i)) = 0) ∧
      ψ (PowerSeries.coeff (m i) (s i)) ≠ 0 := by
  have hzero (i j) (hj : j < m i) : PowerSeries.coeff j (s i) = 0 :=
    R.subtype_injective (((hs i).1 j hj).trans (map_zero _).symm)
  have hord (i) : (PowerSeries.map R.subtype (s i)).order = ↑(m i) :=
    PowerSeries.order_eq_nat.mpr ⟨(hs i).2, (hs i).1⟩
  have he := PowerSeries.order_eq_nat.mpr ⟨hd.2.1, hd.1⟩
  rw [map_prod, PowerSeries.order_prod] at he
  simp_rw [hord, ← Nat.cast_sum] at he
  have hsum : (∑ i, m i) = d := Nat.cast_injective he
  subst d
  let c := PowerSeries.coeff (∑ i, m i) (∏ i, s i)
  have hunit : IsUnit c := by
    refine IsUnit.of_mul_eq_one (⟨_, hd.2.2.2⟩ : R) ?_
    apply R.subtype_injective
    rw [map_mul, map_one]
    exact mul_inv_cancel₀ hd.2.1
  have hn := (hunit.map ψ).ne_zero
  unfold c at hn
  rw [prod_coeff_at_sum s m hzero, map_prod] at hn
  exact fun i => ⟨fun j hj => by rw [hzero i j hj, map_zero],
    Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)⟩

/-- Lift the whole ring map, using the coefficientwise integrality criterion. -/
private theorem integral_evaluation {A : Type*} [CommRing A] (R : ValuationSubring K)
    (f : A →+* PowerSeries K) (hf : ∀ a n, PowerSeries.coeff n (f a) ∈ R) :
    ∃ g : A →+* PowerSeries R, ∀ a, PowerSeries.map R.subtype (g a) = f a := by
  let g (a : A) : PowerSeries R := PowerSeries.mk fun n => ⟨_, hf a n⟩
  have hg (a) : PowerSeries.map R.subtype (g a) = f a := by
    apply PowerSeries.ext
    intro n
    unfold g
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    rfl
  have inj := PowerSeries.map_injective R.subtype R.subtype_injective
  exact ⟨{ toFun := g
           map_one' := inj (by rw [hg, map_one, map_one])
           map_zero' := inj (by rw [hg, map_zero, map_zero])
           map_add' := fun a b => inj (by rw [hg, map_add, map_add, hg, hg])
           map_mul' := fun a b => inj (by rw [hg, map_mul, map_mul, hg, hg]) }, hg⟩

private theorem coeff_toralArc_linear (z : ℕ → Local.toralLie K X) (n : ℕ) (a : X) :
    PowerSeries.coeff n (toralArc z (toralLinear K a)) = z n (1 ⊗ₜ[ℤ] a) := by
  simp [toralArc, toralLinear]

/-- A ring map on the toral algebra with the prescribed action on constants
is represented after extending scalars by the linear forms of its coefficients. -/
private theorem represent_toral_arc [Algebra k L]
    (g : toralAlgebra k X →+* PowerSeries L)
    (hg : ∀ r, g (algebraMap k _ r) = PowerSeries.C (algebraMap k L r)) :
    ∃ z : ℕ → Local.toralLie L X, ∀ f, toralArc z (toralScalarMap k L X f) = g f := by
  let a (n : ℕ) : X →ₗ[ℤ] L :=
    ((PowerSeries.coeff (R := L) n).toAddMonoidHom.comp
      (g.toAddMonoidHom.comp (toralLinearMap k X).toAddMonoidHom)).toIntLinearMap
  let z (n : ℕ) := (a n).liftBaseChange L
  let _ := Algebra.compHom (PowerSeries L) (algebraMap k L)
  let g' : toralAlgebra k X →ₐ[k] PowerSeries L := { g with commutes' := hg }
  let h : toralAlgebra k X →ₐ[k] PowerSeries L :=
    { (toralArc z).toRingHom.comp (toralScalarMap k L X) with
      commutes' := fun r => by
        change toralArc z (toralScalarMap _ _ _ (algebraMap k _ r)) = _
        rw [toralScalarMap_algebraMap, AlgHom.commutes]
        rfl }
  have he : h = g' := by
    apply toralAlgHom_ext
    intro b
    change toralArc z (toralScalarMap _ _ _ (toralLinear k b)) = g (toralLinear k b)
    rw [toralScalarMap_linear]
    apply PowerSeries.ext
    intro n
    rw [coeff_toralArc_linear]
    exact LinearMap.liftBaseChange_one_tmul L (a n) b
  exact ⟨z, DFunLike.congr_fun he⟩

/-- Evaluate the combined twist on the spanning elements of the extended lattice. -/
private theorem twist_iff (P : RootDatum ι X Y) (w : P.weylGroup) (c : K) (n : ℕ)
    (v : Local.toralLie K X) : v ∈ weightSpace (Local.lieAction K P w) c n ↔
      ∀ b : X, c ^ n * v (1 ⊗ₜ[ℤ] (w⁻¹ • b)) = v (1 ⊗ₜ[ℤ] b) := by
  let e : (X →ₗ[ℤ] K) ≃ₗ[K] Local.toralLie K X := LinearMap.liftBaseChangeEquiv K
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  change c ^ n • Local.lieAction K P w v = v ↔ _
  rw [← e.symm.injective.eq_iff, LinearMap.ext_iff]
  apply forall_congr'
  intro b
  change c ^ n * Local.lieAction K P w v (1 ⊗ₜ[ℤ] b) = v (1 ⊗ₜ[ℤ] b) ↔ _
  rw [Local.lieAction_apply]

/-- The linear twist equations descend by injectivity and then specialize. -/
private theorem specialize_twist {R : ValuationSubring K} (ψ : R →+* L)
    (P : RootDatum ι X Y) (w : P.weylGroup) (c : R) (v : ℕ → Local.toralLie K X)
    (z : ℕ → Local.toralLie L X) (a : ℕ → X → R)
    (hv : ∀ n b, R.subtype (a n b) = v n (1 ⊗ₜ[ℤ] b))
    (hz : ∀ n b, ψ (a n b) = z n (1 ⊗ₜ[ℤ] b))
    (ht : v ∈ twistedArcs (Local.lieAction K P w) (R.subtype c)) :
    z ∈ twistedArcs (Local.lieAction L P w) (ψ c) := by
  intro n
  apply (twist_iff _ _ _ _ _).mpr
  intro b
  have he : c ^ n * a n (w⁻¹ • b) = a n b := by
    apply R.subtype_injective
    rw [map_mul, map_pow, hv, hv]
    exact (twist_iff _ _ _ _ _).mp (ht n) b
  rw [← hz, ← hz, ← map_pow, ← map_mul, he]

/-- For two fibres of one integral toral evaluation the twist and all root
orders specialize together, provided the discriminant keeps its leading term. -/
private theorem specialize_cartan [Fintype ι] [Algebra k K] [Algebra k L]
    {R : ValuationSubring K} (ψ : R →+* L) (P : RootDatum ι X Y)
    (w : P.weylGroup) (c : R) (m : ι → ℕ) (d : ℕ)
    (g : toralAlgebra k X →+* PowerSeries R)
    (v : ℕ → Local.toralLie K X) (z : ℕ → Local.toralLie L X)
    (hv : ∀ f, PowerSeries.map R.subtype (g f) = toralArc v (toralScalarMap k K X f))
    (hz : ∀ f, toralArc z (toralScalarMap k L X f) = PowerSeries.map ψ (g f))
    (ht : v ∈ cartanStratum (rootForm K P) (Local.lieAction K P w) (R.subtype c) m)
    (hd : UnitLeadingTerm R d (PowerSeries.map R.subtype (g (rootDiscriminant k P).val))) :
    z ∈ cartanStratum (rootForm L P) (Local.lieAction L P w) (ψ c) m := by
  let a (n : ℕ) (b : X) := PowerSeries.coeff n (g (toralLinear k b))
  have hv' (n b) : R.subtype (a n b) = v n (1 ⊗ₜ[ℤ] b) := by
    unfold a
    rw [← PowerSeries.coeff_map, hv, toralScalarMap_linear, coeff_toralArc_linear]
  have hz' (n b) : ψ (a n b) = z n (1 ⊗ₜ[ℤ] b) := by
    unfold a
    rw [← PowerSeries.coeff_map, ← hz, toralScalarMap_linear, coeff_toralArc_linear]
  refine ⟨specialize_twist ψ P w c v z a hv' hz' ht.1, ?_⟩
  rw [rootDiscriminant_val, map_prod] at hd
  have hs := specialize_orders ψ (fun i => g (toralLinear k (P.root i))) m d
    (fun i => by
      change (∀ j < m i, R.subtype (a j (P.root i)) = 0) ∧ R.subtype (a (m i) (P.root i)) ≠ 0
      simp_rw [hv']
      exact ht.2 i) hd
  intro i
  specialize hs i
  change (∀ j < m i, ψ (a j (P.root i)) = 0) ∧ ψ (a (m i) (P.root i)) ≠ 0 at hs
  simp_rw [hz'] at hs
  exact hs

variable [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y} [Finite P.weylGroup]

/-- Evaluation of invariants defined over the ground field can be performed
before mapping the coefficients of the quotient arc to a field. -/
private theorem invariantArc_map {A : Type*} [CommRing A] (φ : k →+* A) (ρ : A →+* K)
    (F : ToralGenerators k P) (G : ToralGenerators K P)
    (hG : CompatibleGenerators (ρ.comp φ) F G)
    (a : Fin (finrank ℤ X) → PowerSeries A) (p : toralInvariants k P) :
    letI := (ρ.comp φ).toAlgebra
    invariantArc G (fun i => PowerSeries.map ρ (a i)) (invariantScalarMap k K P p) =
      PowerSeries.map ρ (MvPolynomial.eval₂Hom (PowerSeries.C.comp φ) a (F.equiv.symm p)) := by
  let _ := (ρ.comp φ).toAlgebra
  have he := (generatorExtension k K (ρ.comp φ) ι X Y P F).2 G hG (F.equiv.symm p)
  rw [AlgEquiv.apply_symm_apply] at he
  change MvPolynomial.aeval _ (G.equiv.symm (invariantScalarMap k K P p)) = _
  rw [← he, AlgEquiv.symm_apply_apply]
  change MvPolynomial.eval₂Hom PowerSeries.C (fun i => PowerSeries.map ρ (a i))
    (MvPolynomial.map (ρ.comp φ) (F.equiv.symm p)) = _
  rw [MvPolynomial.eval₂Hom_map_hom, MvPolynomial.map_eval₂Hom]
  have hc : PowerSeries.C.comp (ρ.comp φ) =
      (PowerSeries.map ρ).comp (PowerSeries.C.comp φ) := by
    ext r
    simp only [RingHom.comp_apply, PowerSeries.map_C]
  rw [hc]

/-- The extended basic invariants suffice to compare the two algebra maps. -/
private theorem invariantArc_ext (φ : k →+* L) (F : ToralGenerators k P)
    (H : ToralGenerators L P) (hH : CompatibleGenerators φ F H)
    (f g : toralInvariants L P →ₐ[L] PowerSeries L)
    (he : letI := φ.toAlgebra
          ∀ p, f (invariantScalarMap k L P p) = g (invariantScalarMap k L P p)) : f = g := by
  let _ := φ.toAlgebra
  have h : f.comp H.equiv.toAlgHom = g.comp H.equiv.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    have hj := (generatorExtension k L φ ι X Y P F).2 H hH (MvPolynomial.X j)
    rw [MvPolynomial.map_X] at hj
    change f (H.equiv (MvPolynomial.X j)) = g (H.equiv (MvPolynomial.X j))
    rw [hj, he]
  apply AlgHom.ext
  intro p
  obtain ⟨q, rfl⟩ := H.equiv.surjective p
  exact DFunLike.congr_fun h q

/-- Specialization preserves the given Weyl element and every ramified root order. -/
theorem stratumSpecialization :
    StratumSpecializationStatement.{u, v, t, i, x, y} := by
  intro k K L _ _ _ _ R φ ψ ι X Y _ _ _ _ _ _ _ P _ _ b hgood F G H hG hH w ζ m a x hx d hd
  obtain ⟨v, ht, he⟩ := hx
  let _ := (R.subtype.comp φ).toAlgebra
  let _ := (ψ.comp φ).toAlgebra
  let f := (toralArc v).toRingHom.comp (toralScalarMap k K X)
  let e := orderOf w
  have hepos : e ≠ 0 := (orderOf_pos w).ne'
  let q (p : toralInvariants k P) := PowerSeries.expand e hepos
    (MvPolynomial.eval₂Hom (PowerSeries.C.comp φ) a (F.equiv.symm p))
  have hf (p : toralInvariants k P) : f p.val = PowerSeries.map R.subtype (q p) := by
    change toralArc v (invariantScalarMap k K P p).val = _
    rw [← he]
    unfold x q
    rw [invariantArc_map φ R.subtype F G hG, PowerSeries.map_expand]
  have hD : UnitLeadingTerm R (e * d) (f (rootDiscriminant k P).val) := by
    change UnitLeadingTerm R _ (toralArc v (invariantScalarMap k K P (rootDiscriminant k P)).val)
    rw [invariantScalarMap_discriminant, ← he]
    exact expand_unit_leading hd e hepos
  have hfint (p : toralInvariants k P) (n : ℕ) : PowerSeries.coeff n (f p.val) ∈ R := by
    rw [hf, PowerSeries.coeff_map]
    exact (PowerSeries.coeff n (q p)).property
  obtain ⟨g, hg⟩ := integral_evaluation R f (toralOrbitIntegral k ι X Y P b hgood K R f _ hfint hD)
  have inj := PowerSeries.map_injective R.subtype R.subtype_injective
  have hgq (p : toralInvariants k P) : g p.val = q p := inj ((hg p.val).trans (hf p))
  have hgc (r : k) : g (algebraMap k _ r) = PowerSeries.C (φ r) := by
    apply inj
    rw [hg, PowerSeries.map_C]
    change toralArc v (toralScalarMap _ _ _ (algebraMap k _ r)) = _
    rw [toralScalarMap_algebraMap, AlgHom.commutes]
    rfl
  obtain ⟨z, hz⟩ := represent_toral_arc (k := k) (L := L) ((PowerSeries.map ψ).comp g)
    (fun r => by rw [RingHom.comp_apply, hgc, PowerSeries.map_C]; rfl)
  refine ⟨z, specialize_cartan ψ P w (φ ζ) m (e * d) g v z hg hz ht (by rw [hg]; exact hD), ?_⟩
  let l := (PowerSeries.expand e hepos).comp
    (invariantArc H (fun i => PowerSeries.map ψ (a i)))
  let r := (toralArc z).comp (toralInvariants L P).val
  suffices l = r from DFunLike.congr_fun this
  apply invariantArc_ext (ψ.comp φ) F H hH
  intro p
  change PowerSeries.expand e hepos (invariantArc H (fun i => PowerSeries.map ψ (a i))
    (invariantScalarMap k L P p)) = toralArc z (toralScalarMap k L X p.val)
  rw [invariantArc_map φ ψ F H hH, hz, RingHom.comp_apply, hgq]
  exact (PowerSeries.map_expand _ _ _ _).symm

end Langlands.Ngo.DeltaCodimension
