import Langlands.Stabilization.Elliptic.TorusVariation
import Langlands.Stabilization.Elliptic.AdelicTorusLocalCompatibilityProof
import Langlands.Stabilization.Elliptic.AdelicTorusLocalizationProof
import Langlands.Stabilization.Elliptic.KottwitzGroupProof
import Langlands.Stabilization.Elliptic.KottwitzBoundary
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupStructureProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Torus variations and the annihilator of the Kottwitz group -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Elliptic

open Global GroupScheme Galois Endoscopy Endoscopy.LocalDuality
open GroupScheme.AlgebraicFundamentalGroup

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace TorusVariationProof

section Local

variable {F : Type} [Field F] [NumberField F] {L : Type} [Field L] [Algebra F L]
  (p : Adeles F →ₐ[F] L) (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)

omit [NumberField F] in
theorem smul_def {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : Gal(AlgebraicClosure L/L)) (y : LocalPoints F L T) :
    σ • y = Lie.affineMap T.toGrp (σ.restrictScalars F).toAlgHom y := rfl

theorem localProjection_conj (σ : Gal(AlgebraicClosure L/L)) :
    (localProjection F L p j).comp (TensorGaloisPoint.coefficientConjugate F
      (AlgebraicClosure F) (Adeles F) (decompositionMonoidHom L j σ)) =
      (σ.restrictScalars F).toAlgHom.comp (localProjection F L p j) := by
  apply Algebra.TensorProduct.ext'
  intro c r
  simp only [AlgHom.comp_apply, TensorGaloisPoint.coefficientConjugate_tmul, localProjection,
    Algebra.TensorProduct.lift_tmul, map_mul, IsScalarTower.coe_toAlgHom']
  rw [decompositionMonoidHom_apply]
  change _ = σ (j c) * σ (algebraMap L _ (p r))
  rw [AlgEquiv.commutes]

variable {T U : CommGroupScheme (Spec (CommRingCat.of F))}

theorem localPoint_conj (σ : Gal(AlgebraicClosure L/L)) (x : OverAdeles F T.toGrp) :
    localPoint F L T p j (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp
      (decompositionMonoidHom L j σ) x) = σ • localPoint F L T p j x := by
  rw [smul_def]
  change Lie.affineMap T.toGrp (localProjection F L p j) (Lie.affineMap T.toGrp
    (TensorGaloisPoint.coefficientConjugate F (AlgebraicClosure F) (Adeles F)
      (decompositionMonoidHom L j σ)) x) =
    Lie.affineMap T.toGrp (σ.restrictScalars F).toAlgHom
      (Lie.affineMap T.toGrp (localProjection F L p j) x)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, localProjection_conj]

/-- The local cocycle of an adelic cocycle. -/
def localCocycle {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) :
    TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T) :=
  ⟨fun σ => localPoint F L T p j (b (decompositionMonoidHom L j σ)), fun σ τ => by
    simp only [map_mul, hb.2, localPoint_conj]⟩

theorem localCocycle_isLocallyConstant {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) : IsLocallyConstant (localCocycle p j hb).val :=
  (hb.1.comp_continuous (continuous_decompositionMonoidHom j)).comp
    (fun x => localPoint F L T p j x)

/-- The local class of an adelic cocycle. -/
def localClass {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) : LocalTorusH1 F L T :=
  lcClass (localCocycle p j hb) (localCocycle_isLocallyConstant p j hb)

theorem isLocalComponent_localClass {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) : IsLocalComponent F L T p j b (localClass p j hb) :=
  ⟨localCocycle p j hb, localCocycle_isLocallyConstant p j hb, rfl, fun _ => rfl⟩

theorem IsLocalComponent.eq {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) {c : LocalTorusH1 F L T}
    (hc : IsLocalComponent F L T p j b c) : c = localClass p j hb := by
  obtain ⟨z, hz, rfl, hzb⟩ := hc
  have : z = localCocycle p j hb := Subtype.ext (funext hzb)
  subst this
  rfl

theorem lcClass_eq_one {Δ G : Type*} [Group Δ] [TopologicalSpace Δ] [CommGroup G]
    [MulDistribMulAction Δ G] (z : TwistedConjugacy.Cocycle Δ G) (hz : IsLocallyConstant z.val)
    (s : G) (hs : ∀ σ, z.val σ = s * (σ • s)⁻¹) : lcClass z hz = 1 := by
  apply Subtype.ext
  change Quotient.mk _ z = Quotient.mk _ _
  refine Quotient.sound ⟨s, fun σ => ?_⟩
  change (1 : G) = s⁻¹ * z.val σ * σ • s
  rw [hs]
  group

theorem localClass_eq_one {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b) (t : OverAdeles F T.toGrp)
    (ht : ∀ σ, b σ = t * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp
      σ t)⁻¹) : localClass p j hb = 1 := by
  refine lcClass_eq_one _ _ (localPoint F L T p j t) fun σ => ?_
  change localPoint F L T p j (b _) = _
  rw [ht, map_mul, map_inv, localPoint_conj]

theorem localPoint_map (f : T ⟶ U) (x : OverAdeles F T.toGrp) :
    localPoint F L U p j (GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F)) x) =
      localPointMap F L f (localPoint F L T p j x) := by
  change Lie.affineMap U.toGrp (localProjection F L p j) (x ≫ _) =
    Lie.affineMap T.toGrp (localProjection F L p j) x ≫ _
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

theorem isAdelicCocycle_coboundary {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsLocallyConstant b) (t : OverAdeles F T.toGrp)
    (ht : ∀ σ, b σ = t * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp
      σ t)⁻¹) : IsAdelicCocycle F T b := by
  refine ⟨hb, fun σ τ => ?_⟩
  rw [ht, ht, ht, map_mul, map_inv, TensorGaloisPoint.conjugate_mul]
  group

omit [NumberField F] in
theorem localPointMap_smul (f : T ⟶ U) (σ : Gal(AlgebraicClosure L/L)) (x : LocalPoints F L T) :
    localPointMap F L f (σ • x) = σ • localPointMap F L f x := by
  rw [smul_def, smul_def]
  change Lie.affineMap T.toGrp _ x ≫ _ = Lie.affineMap U.toGrp _ (x ≫ _)
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

/-- Homomorphisms of tori commute with the Galois action on points over the geometric
adeles. -/
theorem affinePointsTarget_conjugate (f : T ⟶ U) (σ : Gal(AlgebraicClosure F/F))
    (x : OverAdeles F T.toGrp) :
    GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
      (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))
      (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) T.toGrp σ x) =
    TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) U.toGrp σ
      (GroupScheme.affinePointsTarget T.toGrp (CommGroupScheme.groupHom f)
        (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F)) x) := by
  change Lie.affineMap T.toGrp _ x ≫ _ = Lie.affineMap U.toGrp _ (x ≫ _)
  rw [Lie.affineMap_apply, Lie.affineMap_apply, Category.assoc]

variable (L) in
/-- The local pushforward `H¹(L, T) → H¹(L, U)` along a homomorphism of tori. -/
def localMap (f : T ⟶ U) : LocalTorusH1 F L T →* LocalTorusH1 F L U :=
  mapContinuousH1Hom (localPointMap F L f) (localPointMap_smul f)

omit [NumberField F] in
theorem localMap_lcClass (f : T ⟶ U)
    (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure L/L) (LocalPoints F L T))
    (hz : IsLocallyConstant z.val) :
    localMap L f (lcClass z hz) =
      lcClass (mapCocycle (localPointMap F L f) (localPointMap_smul f) z)
        (hz.comp (localPointMap F L f)) :=
  rfl

theorem lcClass_surjective {Δ H : Type*} [Group Δ] [TopologicalSpace Δ] [CommGroup H]
    [MulDistribMulAction Δ H] (c : StableOrbit.LocallyConstantH1 Δ H) :
    ∃ (z : TwistedConjugacy.Cocycle Δ H) (hz : IsLocallyConstant z.val), lcClass z hz = c := by
  obtain ⟨z, hz, h⟩ := c.property
  exact ⟨z, hz, Subtype.ext h⟩

theorem lcClass_congr {Δ H : Type*} [Group Δ] [TopologicalSpace Δ] [CommGroup H]
    [MulDistribMulAction Δ H] {z z' : TwistedConjugacy.Cocycle Δ H} (h : z = z')
    (hz : IsLocallyConstant z.val) (hz' : IsLocallyConstant z'.val) :
    lcClass z hz = lcClass z' hz' := by
  subst h
  rfl

/-- The local class of the image of an adelic cocycle is the local pushforward of its local
class. -/
theorem localClass_map (f : T ⟶ U) {b : Gal(AlgebraicClosure F/F) → OverAdeles F T.toGrp}
    (hb : IsAdelicCocycle F T b)
    (hb' : IsAdelicCocycle F U fun σ => GroupScheme.affinePointsTarget T.toGrp
      (CommGroupScheme.groupHom f) (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F)) (b σ)) :
    localClass p j hb' = localMap L f (localClass p j hb) :=
  lcClass_congr (Subtype.ext (funext fun _ => localPoint_map p j f _)) _
    ((localCocycle_isLocallyConstant p j hb).comp (localPointMap F L f))

end Local

section Lifting

open Multiplicative Representation

variable {Δ M₁ M : Type*} [Group Δ] [AddCommGroup M₁] [AddCommGroup M]
  (ρ₁ : Representation ℤ Δ M₁) (ρ : Representation ℤ Δ M)

/-- Invariant integral forms detect the quotient of the coinvariants by torsion. -/
theorem torsion_iff_invariant [Module.Finite ℤ M₁] (x : M₁) :
    Coinvariants.mk ρ₁ x ∈ Submodule.torsion ℤ (Coinvariants ρ₁) ↔
      ∀ f : M₁ →ₗ[ℤ] ℤ, (∀ σ y, f (ρ₁ σ y) = f y) → f x = 0 := by
  constructor
  · rintro ⟨n, hn⟩ f hf
    let g := Coinvariants.lift ρ₁ f (fun σ => LinearMap.ext (hf σ))
    have h : n.val • f x = 0 := by
      change n.val • g (Coinvariants.mk ρ₁ x) = 0
      rw [← map_smul, show n.val • Coinvariants.mk ρ₁ x = 0 from hn, map_zero]
    exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.coe_ne_zero n)
  · intro h
    have : Module.Finite ℤ (Coinvariants ρ₁) := Coinvariants.instFinite ρ₁
    let T := Submodule.torsion ℤ (Coinvariants ρ₁)
    apply (Submodule.Quotient.mk_eq_zero T).mp
    apply (Module.forall_dual_apply_eq_zero_iff ℤ _).mp
    intro φ
    exact h (φ.comp (T.mkQ.comp (Coinvariants.mk ρ₁))) fun σ y =>
      congrArg (fun t => φ (T.mkQ t)) (Coinvariants.mk_self_apply ρ₁ σ y)

/-- The identity component is tested by evaluation at the elements annihilated by all
invariant integral forms. -/
theorem component_eq_one_iff [Module.Finite ℤ M₁] (κ : fixedDual ρ₁) :
    component ρ₁ κ = 1 ↔ ∀ x : M₁,
      (∀ f : M₁ →ₗ[ℤ] ℤ, (∀ σ y, f (ρ₁ σ y) = f y) → f x = 0) → κ.val (ofAdd x) = 1 := by
  obtain ⟨_, _, e, he⟩ := componentDuality ρ₁
  rw [← map_eq_one_iff e e.injective, he]
  constructor
  · intro h x hx
    let t : TorsionCoinvariants ρ₁ :=
      ⟨Coinvariants.mk ρ₁ x, (torsion_iff_invariant ρ₁ x).mpr hx⟩
    exact DFunLike.congr_fun h (ofAdd t)
  · intro h
    apply MonoidHom.ext
    intro t
    obtain ⟨x, hx⟩ := Coinvariants.mk_surjective ρ₁ t.toAdd.val
    change onCoinvariants ρ₁ κ (ofAdd t.toAdd.val) = 1
    rw [← hx]
    exact h x ((torsion_iff_invariant ρ₁ x).mp (hx.symm ▸ t.toAdd.property))

/-- If `inc : M₁ → M` is injective and equivariant, `M` is free and the action on `M` factors
through a finite quotient, then an element of `M₁` whose image is killed by all invariant
integral forms on `M` is killed by all invariant integral forms on `M₁`. The proof applies
the norm of the finite quotient. -/
theorem invariant_zero_of_map [Module.Free ℤ M] [Finite (Δ ⧸ ρ.ker)]
    (inc : M₁ →ₗ[ℤ] M) (hinc : Function.Injective inc) (hincρ : ∀ σ x, inc (ρ₁ σ x) = ρ σ (inc x))
    (x : M₁) (hx : ∀ g : M →ₗ[ℤ] ℤ, (∀ σ y, g (ρ σ y) = g y) → g (inc x) = 0)
    (f : M₁ →ₗ[ℤ] ℤ) (hf : ∀ σ y, f (ρ₁ σ y) = f y) : f x = 0 := by
  classical
  let : Fintype (Δ ⧸ ρ.ker) := Fintype.ofFinite _
  let ρ' : Δ ⧸ ρ.ker →* Module.End ℤ M := QuotientGroup.lift ρ.ker ρ le_rfl
  have hρ' : ∀ q : Δ ⧸ ρ.ker, ρ' q = ρ q.out := fun q => by
    conv_lhs => rw [← QuotientGroup.out_eq' q]
    rfl
  let N : Module.End ℤ M := ∑ q, ρ' q
  have hN : ∀ σ y, N (ρ σ y) = N y := by
    intro σ y
    simp only [N, LinearMap.sum_apply]
    change ∑ q, (ρ' q * ρ' (σ : Δ ⧸ ρ.ker)) y = ∑ q, ρ' q y
    simp_rw [← map_mul]
    exact Fintype.sum_equiv (Equiv.mulRight (σ : Δ ⧸ ρ.ker)) _ _ (fun q => rfl)
  have h0 : N (inc x) = 0 := by
    apply (Module.forall_dual_apply_eq_zero_iff ℤ (N (inc x))).mp
    intro g
    exact hx (g ∘ₗ N) fun σ y => by simp only [LinearMap.comp_apply, hN]
  have h1 : inc (∑ q : Δ ⧸ ρ.ker, ρ₁ q.out x) = 0 := by
    rw [map_sum, ← h0]
    simp only [N, LinearMap.sum_apply, hρ', hincρ]
  have h2 : ∑ q : Δ ⧸ ρ.ker, ρ₁ q.out x = 0 := hinc (h1.trans (map_zero inc).symm)
  have h3 : (Fintype.card (Δ ⧸ ρ.ker) : ℤ) * f x = 0 := by
    have := congrArg f h2
    rw [map_sum, map_zero] at this
    simp only [hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
    exact this
  exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast Fintype.card_ne_zero)

/-- A fixed character in the identity component extends, along an injective equivariant map
into a free lattice whose action factors through a finite quotient, to a fixed character. -/
theorem exists_fixed_lift [Module.Finite ℤ M₁] [Module.Free ℤ M] [Finite (Δ ⧸ ρ.ker)]
    (inc : M₁ →ₗ[ℤ] M) (hinc : Function.Injective inc) (hincρ : ∀ σ x, inc (ρ₁ σ x) = ρ σ (inc x))
    (mu : fixedDual ρ₁) (hmu : component ρ₁ mu = 1) :
    ∃ mu' : fixedDual ρ, ∀ x, mu'.val (ofAdd (inc x)) = mu.val (ofAdd x) := by
  rw [component_eq_one_iff] at hmu
  let P : AddSubgroup M :=
    { carrier := {y | ∀ g : M →ₗ[ℤ] ℤ, (∀ σ y, g (ρ σ y) = g y) → g y = 0}
      add_mem' := fun {a b} ha hb g hg => by
        rw [map_add, ha g hg, hb g hg, add_zero]
      zero_mem' := fun g _ => map_zero g
      neg_mem' := fun {a} ha g hg => by
        rw [map_neg, ha g hg, neg_zero] }
  let φ : M₁ →+ M ⧸ P := (QuotientAddGroup.mk' P).comp inc.toAddMonoidHom
  have hker : φ.ker ≤ (MonoidHom.toAdditiveRight mu.val).ker := by
    intro x hx
    have hxP : inc x ∈ P := (QuotientAddGroup.eq_zero_iff _).mp hx
    exact congrArg Additive.ofMul (hmu x (invariant_zero_of_map ρ₁ ρ inc hinc hincρ x hxP))
  let mu₀ : M₁ ⧸ φ.ker →+ Additive ℂˣ :=
    QuotientAddGroup.lift φ.ker (MonoidHom.toAdditiveRight mu.val) hker
  let : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : ℂ) (Nat.pos_of_ne_zero hn)
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact x.toMul.ne_zero (hy.symm.trans (zero_pow hn))
    exact ⟨Additive.ofMul (Units.mk0 y hy0), Units.ext hy⟩
  let : DivisibleBy (Additive ℂˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ) mu₀
  refine ⟨⟨AddMonoidHom.toMultiplicativeLeft (ψ.comp (QuotientAddGroup.mk' P)),
    fun σ y => ?_⟩, fun x => ?_⟩
  · change Additive.toMul (ψ (QuotientAddGroup.mk (ρ σ y))) =
      Additive.toMul (ψ (QuotientAddGroup.mk y))
    congr 2
    refine QuotientAddGroup.eq.mpr fun g hg => ?_
    rw [map_add, map_neg, hg σ y, neg_add_cancel]
  · exact congrArg Additive.toMul (DFunLike.congr_fun hψ (QuotientAddGroup.mk x))

/-- In a finite abelian group, an element killed by every complex character that kills a
subgroup lies in the subgroup. -/
theorem mem_of_forall_character {C : Type*} [CommGroup C] [Finite C] (B : Subgroup C) (c : C)
    (h : ∀ χ : C →* ℂˣ, (∀ b ∈ B, χ b = 1) → χ c = 1) : c ∈ B := by
  have hd : Monoid.exponent C ≠ 0 := Monoid.exponent_ne_zero_of_finite
  let : NeZero (Monoid.exponent C) := ⟨hd⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent C) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ hd⟩, rootsOfUnity.isCyclic ℂ _⟩
  exact (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ B c).mp h

/-- Every complex character of the character group of a finite abelian group is evaluation
at an element. -/
theorem exists_eval {C : Type*} [CommGroup C] [Finite C] (X : (C →* ℂˣ) →* ℂˣ) :
    ∃ c : C, ∀ χ : C →* ℂˣ, X χ = χ c := by
  have hd : Monoid.exponent C ≠ 0 := Monoid.exponent_ne_zero_of_finite
  let : NeZero (Monoid.exponent C) := ⟨hd⟩
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent C) :=
    ⟨⟨_, Complex.isPrimitiveRoot_exp _ hd⟩, rootsOfUnity.isCyclic ℂ _⟩
  exact ⟨CommGroup.monoidHomMonoidHomEquiv C ℂ X, fun χ =>
    (CommGroup.apply_monoidHomMonoidHomEquiv ℂ χ X).symm⟩

end Lifting

section Forward

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The scalar-extension map `T₁ → T` on points over the geometric adeles. -/
abbrev adelicScMap (a : Choice F G) :
    OverAdeles F a.scTorus.toGrp →* OverAdeles F a.torus.toGrp :=
  GroupScheme.affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus)
    (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))

/-- A local pairing kills the class of a cocycle of `T₁` that becomes a coboundary in `T`,
against a character of `X_*(T₁)` that lifts to a locally fixed character of `X_*(T)`. -/
theorem localPairing_eq_one {L : Type} [Field L] [Algebra F L] (p : Adeles F →ₐ[F] L)
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ))
    (he : IsNaturalLocalPairing F L j e) (a : Choice F G)
    (κ : fixedDual (scAction a)) (hκ : κ ∈ liftableAt a (decompositionMonoidHom L j))
    {b : Gal(AlgebraicClosure F/F) → OverAdeles F a.scTorus.toGrp}
    (hb : IsAdelicCocycle F a.scTorus b) (t : OverAdeles F a.torus.toGrp)
    (ht : ∀ σ, adelicScMap a (b σ) =
      t * (TensorGaloisPoint.conjugate F (AlgebraicClosure F) (Adeles F) a.torus.toGrp σ t)⁻¹) :
    e a.scTorus (localClass p j hb) (localComponent F a.scTorus (decompositionMonoidHom L j) κ) =
      1 := by
  obtain ⟨l, hlmem, hl⟩ := Subgroup.mem_map.mp (Subgroup.mem_comap.mp hκ)
  have hb' : IsAdelicCocycle F a.torus fun σ => adelicScMap a (b σ) :=
    isAdelicCocycle_coboundary (hb.1.comp _) t ht
  have h := he a.scTorus a.torus a.scToTorus a.scPreimage_isTorus a.isMaximal.1
    (restrictDual (geometricAction F a.scTorus) (decompositionMonoidHom L j) κ) ⟨l, hlmem⟩
    (fun x => by
      change (fixedDual (scAction a)).subtype κ (Multiplicative.ofAdd x) = _
      rw [← hl]; rfl) (localCocycle p j hb) (localCocycle_isLocallyConstant p j hb)
    (localCocycle p j hb') (localCocycle_isLocallyConstant p j hb')
    (fun σ => localPoint_map p j a.scToTorus _)
  change e a.scTorus (localClass p j hb) (component _ (restrictDual _ _ κ)) = 1
  rw [localClass, ← h]
  change e a.torus (localClass p j hb') _ = 1
  rw [localClass_eq_one p j hb' t ht, map_one, MonoidHom.one_apply]

/-- A torus variation pairs trivially with every element of the Kottwitz group. -/
theorem hasAdelicTorusValue_of_isTorusVariation (hGTN : GlobalTorusTateNakayamaStatement)
    (hLoc : AdelicTorusLocalizationStatement) (hComp : AdelicTorusLocalCompatibilityStatement)
    (a : Choice F G) (y : TorusAdeleH1 F a.scTorus) (hy : IsTorusVariation a y)
    (κ : kottwitzGroup a) : HasAdelicTorusValue F a.scTorus y κ.val 1 := by
  obtain ⟨t, b, z, hz, hblc, hbco, hbt, hbz, rfl⟩ := hy
  have hb : IsAdelicCocycle F a.scTorus b := ⟨hblc, hbco⟩
  obtain ⟨-, e, he, -⟩ := hGTN F a.scTorus a.scPreimage_isTorus
  obtain ⟨eF, eR, -, hnatF, hnatR, hprod⟩ := hComp F
  obtain ⟨S, hS⟩ := (hLoc F a.scTorus a.scPreimage_isTorus).1 b hb
  have hκ := Subgroup.mem_inf.mp κ.2
  replace hκ := And.intro (Subgroup.mem_iInf.mp hκ.1) (Subgroup.mem_iInf.mp hκ.2)
  refine (he _ κ.val 1).mp ?_
  rw [hprod a.scTorus a.scPreimage_isTorus e he b hb z hz hbz S
    (fun v => localClass (adeleFiniteEvaluation F v) ((PlaceEmbeddings.standard F).finite v) hb)
    (fun w => localClass (adeleInfiniteEvaluation F w.1)
      ((PlaceEmbeddings.standard F).infinite w.1) hb)
    (fun v => isLocalComponent_localClass _ _ hb) (fun w => isLocalComponent_localClass _ _ hb)
    (fun v hv => hS v hv _ (isLocalComponent_localClass _ _ hb)) κ.val,
    Finset.prod_eq_one fun v _ =>
      localPairing_eq_one _ _ (fun T => eF T v) (hnatF v) a κ.val (hκ.1 v) hb t hbt,
    finprod_eq_one_of_forall_eq_one fun w =>
      localPairing_eq_one _ _ (fun T => eR T w) (hnatR w) a κ.val (hκ.2 w) hb t hbt, mul_one]

end Forward

section Converse

open Multiplicative

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Restriction of locally fixed characters of `X_*(T)` to `X_*(T₁)`. -/
def localToSc (a : Choice F G) {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F)) :
    fixedDual ((torusAction a).comp d) →* fixedDual ((scAction a).comp d) where
  toFun l := ⟨toScDual a l.val, fun σ x => by
    change l.val (ofAdd (a.corootMap _ (scAction a (d σ) x))) =
      l.val (ofAdd (a.corootMap _ x))
    rw [← a.corootMap_galois]
    exact l.property σ _⟩
  map_one' := rfl
  map_mul' _ _ := rfl

omit [NumberField F] in
/-- The coroot map is equivariant for the restricted actions. -/
theorem corootMap_comp (a : Choice F G) {Δ : Type} [Group Δ] (d : Δ →* Gal(AlgebraicClosure F/F))
    (σ : Δ) (x : a.scLattice (AlgebraicClosure F)) :
    a.corootMap (AlgebraicClosure F) (((scAction a).comp d) σ x) =
      ((torusAction a).comp d) σ (a.corootMap (AlgebraicClosure F) x) :=
  (a.corootMap_galois (AlgebraicClosure F) (d σ) x).symm

/-- If every local class of `T₁` that dies in `T` pairs trivially with the restriction of `κ`,
then the component of the restriction of `κ` comes from a locally fixed character of `X_*(T)`.
The proof uses local duality for `T₁` and `T` and finite abelian duality on the local
component group of `T₁`. -/
theorem localComponent_mem_range {L : Type} [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ))
    (he : IsNaturalLocalPairing F L j e) (a : Choice F G)
    (hbij₁ : Function.Bijective (e a.scTorus)) (hbij : Function.Bijective (e a.torus))
    (κ : fixedDual (scAction a))
    (h : ∀ c, localMap L a.scToTorus c = 1 →
      e a.scTorus c (localComponent F a.scTorus (decompositionMonoidHom L j) κ) = 1) :
    localComponent F a.scTorus (decompositionMonoidHom L j) κ ∈
      ((component ((scAction a).comp (decompositionMonoidHom L j))).comp
        (localToSc a (decompositionMonoidHom L j))).range := by
  have : Module.Finite ℤ (a.scLattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus).finite_cocharacterLattice
  have : Finite (LocalComponents F a.scTorus (decompositionMonoidHom L j)) :=
    (componentDuality ((scAction a).comp (decompositionMonoidHom L j))).2.1
  apply mem_of_forall_character
  intro χ hχ
  obtain ⟨c, rfl⟩ := hbij₁.2 χ
  obtain ⟨z, hz, rfl⟩ := lcClass_surjective c
  apply h
  apply hbij.1
  rw [map_one]
  apply MonoidHom.ext
  intro q
  obtain ⟨l, rfl⟩ := QuotientGroup.mk'_surjective _ q
  rw [localMap_lcClass, MonoidHom.one_apply]
  change e a.torus _ (component _ l) = 1
  rw [he a.scTorus a.torus a.scToTorus a.scPreimage_isTorus a.isMaximal.1
    (localToSc a (decompositionMonoidHom L j) l) l (fun x => rfl) z hz _ _ (fun σ => rfl)]
  exact hχ _ ⟨l, rfl⟩

/-- The local Galois action on `X_*(T)` factors through a finite quotient. -/
theorem finite_quotient_ker {L : Type} [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (a : Choice F G) :
    Finite (Gal(AlgebraicClosure L/L) ⧸ ((torusAction a).comp (decompositionMonoidHom L j)).ker) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  have : IsGalois L (AlgebraicClosure L) := IsGalois.mk
  exact Subgroup.quotient_finite_of_isOpen _
    ((torusAction_open a).preimage (continuous_decompositionMonoidHom j))

set_option maxHeartbeats 400000 in
/-- If the component of the restriction of `κ` to a decomposition group comes from a locally
fixed character of `X_*(T)`, then `κ` lifts to a locally fixed character of `X_*(T)`: the
quotient lies in the identity component and lifts by `exists_fixed_lift`. -/
theorem mem_liftableAt_of_component {L : Type} [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L) (a : Choice F G)
    (κ : fixedDual (scAction a))
    (l : fixedDual ((torusAction a).comp (decompositionMonoidHom L j)))
    (hl : component ((scAction a).comp (decompositionMonoidHom L j))
      (localToSc a (decompositionMonoidHom L j) l) =
        localComponent F a.scTorus (decompositionMonoidHom L j) κ) :
    κ ∈ liftableAt a (decompositionMonoidHom L j) := by
  have : Module.Finite ℤ (a.scLattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus).finite_cocharacterLattice
  have : Module.Free ℤ (a.lattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.torus a.isMaximal.1).free_finite_cocharacterLattice.1
  have := finite_quotient_ker j a
  have h1 : component _ (restrictDual _ (decompositionMonoidHom L j) κ *
      (localToSc a (decompositionMonoidHom L j) l)⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact hl.symm
  obtain ⟨m, hm⟩ := exists_fixed_lift ((scAction a).comp (decompositionMonoidHom L j))
    ((torusAction a).comp (decompositionMonoidHom L j)) (a.corootMap (AlgebraicClosure F))
    (a.corootMap_injective (AlgebraicClosure F)) (corootMap_comp a (decompositionMonoidHom L j)) _ h1
  refine Subgroup.mem_comap.mpr (Subgroup.mem_map.mpr ⟨l.val * m.val, (l * m).property, ?_⟩)
  apply MonoidHom.ext
  intro x
  change l.val (ofAdd (a.corootMap _ x.toAdd)) * m.val (ofAdd (a.corootMap _ x.toAdd)) =
    κ.val x
  rw [hm]
  change l.val (ofAdd (a.corootMap _ x.toAdd)) *
    (κ.val x * (l.val (ofAdd (a.corootMap _ x.toAdd)))⁻¹) = κ.val x
  rw [mul_comm (κ.val x), mul_inv_cancel_left]

/-- Local criterion for liftability: if every local class of `T₁` that dies in `T` pairs
trivially with the restriction of `κ`, then `κ` lifts to a locally fixed character of `X_*(T)`. -/
theorem mem_liftableAt {L : Type} [Field L] [Algebra F L]
    (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure L)
    (e : ∀ T : CommGroupScheme (Spec (CommRingCat.of F)),
      LocalTorusH1 F L T →* (LocalComponents F T (decompositionMonoidHom L j) →* ℂˣ))
    (he : IsNaturalLocalPairing F L j e) (a : Choice F G)
    (hbij₁ : Function.Bijective (e a.scTorus)) (hbij : Function.Bijective (e a.torus))
    (κ : fixedDual (scAction a))
    (h : ∀ c, localMap L a.scToTorus c = 1 →
      e a.scTorus c (localComponent F a.scTorus (decompositionMonoidHom L j) κ) = 1) :
    κ ∈ liftableAt a (decompositionMonoidHom L j) := by
  obtain ⟨l, hl⟩ := localComponent_mem_range j e he a hbij₁ hbij κ h
  exact mem_liftableAt_of_component j a κ l hl

end Converse

section Variation

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The torus variations form a subgroup: data are multiplied and inverted pointwise. -/
def variationSubgroup (a : Choice F G) : Subgroup (TorusAdeleH1 F a.scTorus) where
  carrier := {y | IsTorusVariation a y}
  one_mem' := ⟨1, fun _ => 1, ⟨fun _ => 1, fun σ τ => by simp⟩, IsLocallyConstant.const 1,
    IsLocallyConstant.const 1, fun σ τ => by simp, fun σ => by simp, fun σ => by simp, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨t, b, z, hz, hblc, hbco, hbt, hbz, rfl⟩ ⟨t', b', z', hz', hblc', hbco', hbt', hbz', rfl⟩
    refine ⟨t * t', fun σ => b σ * b' σ, mulCocycle z z', hz.mul hz', hblc.mul hblc',
      fun σ τ => ?_, fun σ => ?_, fun σ => ?_, rfl⟩
    · dsimp only
      rw [hbco, hbco', map_mul]
      exact mul_mul_mul_comm _ _ _ _
    · rw [map_mul, hbt, hbt', map_mul, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · rw [map_mul, hbz, hbz']
      rfl
  inv_mem' := by
    rintro _ ⟨t, b, z, hz, hblc, hbco, hbt, hbz, rfl⟩
    refine ⟨t⁻¹, fun σ => (b σ)⁻¹, invCocycle z, hz.inv, hblc.inv, fun σ τ => ?_, fun σ => ?_,
      fun σ => ?_, rfl⟩
    · dsimp only
      rw [hbco, mul_inv, map_inv]
    · rw [map_inv, hbt, map_inv, mul_inv]
    · rw [map_inv, hbz]
      rfl

/-- A finitely supported family of local classes of `T₁` which become trivial in `T` is the
family of components of an adelic cocycle `b` whose class is a torus variation: the
localization statement for `T₁` realizes the family, and the one for `T` makes the image
of `b` a coboundary. -/
theorem exists_variation (hLoc : AdelicTorusLocalizationStatement) (a : Choice F G)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (cF : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) a.scTorus)
    (cR : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
      LocalTorusH1 F w.1.Completion a.scTorus)
    (hS : ∀ v ∉ S, cF v = 1)
    (hF : ∀ v, localMap (v.adicCompletion F) a.scToTorus (cF v) = 1)
    (hR : ∀ w, localMap w.1.Completion a.scToTorus (cR w) = 1) :
    ∃ (b : Gal(AlgebraicClosure F/F) → OverAdeles F a.scTorus.toGrp)
      (_ : IsAdelicCocycle F a.scTorus b)
      (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F a.scTorus))
      (hz : IsLocallyConstant z.val),
      (∀ σ, QuotientGroup.mk' (geometricDiagonal F a.scTorus.toGrp).range (b σ) = z.val σ) ∧
      IsTorusVariation a (lcClass z hz) ∧
      (∀ v, IsFiniteComponent F a.scTorus v b (cF v)) ∧
      ∀ w, IsRealComponent F a.scTorus w b (cR w) := by
  obtain ⟨b, hb, hbF, hbR⟩ := (hLoc F a.scTorus a.scPreimage_isTorus).2.2 S cF cR hS
  let i := GroupScheme.affinePointsTarget a.scTorus.toGrp (CommGroupScheme.groupHom a.scToTorus)
    (CommAlgCat.of F (AlgebraicClosure F ⊗[F] Adeles F))
  have hib : IsAdelicCocycle F a.torus fun σ => i (b σ) :=
    ⟨hb.1.comp i, fun σ τ => by dsimp only; rw [hb.2, map_mul, affinePointsTarget_conjugate]⟩
  obtain ⟨t, ht⟩ := (hLoc F a.torus a.isMaximal.1).2.1 _ hib
    (fun v c hc => by
      rw [IsLocalComponent.eq _ _ hib hc, localClass_map _ _ a.scToTorus hb hib,
        ← IsLocalComponent.eq _ _ hb (hbF v)]
      exact hF v)
    (fun w c hc => by
      rw [IsLocalComponent.eq _ _ hib hc, localClass_map _ _ a.scToTorus hb hib,
        ← IsLocalComponent.eq _ _ hb (hbR w)]
      exact hR w)
  let z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F a.scTorus) :=
    ⟨fun σ => QuotientGroup.mk' (geometricDiagonal F a.scTorus.toGrp).range (b σ),
      fun σ τ => by
        dsimp only
        rw [hb.2, map_mul]
        rfl⟩
  have hz : IsLocallyConstant z.val := hb.1.comp _
  exact ⟨b, hb, z, hz, fun σ => rfl, ⟨t, b, z, hz, hb.1, hb.2, ht, fun σ => rfl, rfl⟩, hbF, hbR⟩

end Variation

section Pairing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The product formula of `AdelicTorusLocalCompatibilityStatement` for one torus `T` and one
global isomorphism `e`. -/
def ProductFormula
    (eF : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : HeightOneSpectrum (𝓞 F)),
      LocalTorusH1 F (v.adicCompletion F) T →*
        (LocalComponents F T (finiteDecomposition F v) →* ℂˣ))
    (eR : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (w : {w : NumberField.InfinitePlace F // w.IsReal}),
      LocalTorusH1 F w.1.Completion T →* (LocalComponents F T (realDecomposition F w) →* ℂˣ))
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (e : TorusAdeleH1 F T ≃* (Components (geometricAction F T) →* ℂˣ)) : Prop :=
  ∀ b, IsAdelicCocycle F T b →
    ∀ (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F T))
      (hz : IsLocallyConstant z.val),
      (∀ σ, QuotientGroup.mk' (geometricDiagonal F T.toGrp).range (b σ) = z.val σ) →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 F)))
      (cF : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) T)
      (cR : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal}, LocalTorusH1 F w.1.Completion T),
      (∀ v, IsFiniteComponent F T v b (cF v)) → (∀ w, IsRealComponent F T w b (cR w)) →
      (∀ v ∉ S, cF v = 1) →
      ∀ κ, e (lcClass z hz) (component (geometricAction F T) κ) =
        (∏ v ∈ S, eF T v (cF v) (localComponent F T (finiteDecomposition F v) κ)) *
          ∏ᶠ w, eR T w (cR w) (localComponent F T (realDecomposition F w) κ)

/-- A character which is trivial on all torus variations pairs trivially at a finite place
with every local class of `T₁` which becomes trivial in `T`. -/
theorem finitePairing_eq_one (hLoc : AdelicTorusLocalizationStatement) (a : Choice F G)
    {eF : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : HeightOneSpectrum (𝓞 F)),
      LocalTorusH1 F (v.adicCompletion F) T →*
        (LocalComponents F T (finiteDecomposition F v) →* ℂˣ)}
    {eR : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (w : {w : NumberField.InfinitePlace F // w.IsReal}),
      LocalTorusH1 F w.1.Completion T →* (LocalComponents F T (realDecomposition F w) →* ℂˣ)}
    {e : TorusAdeleH1 F a.scTorus ≃* (Components (geometricAction F a.scTorus) →* ℂˣ)}
    (hprod : ProductFormula eF eR a.scTorus e) (κ : fixedDual (scAction a))
    (hκ : ∀ y, IsTorusVariation a y → e y (component (scAction a) κ) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (c : LocalTorusH1 F (v.adicCompletion F) a.scTorus)
    (hc : localMap (v.adicCompletion F) a.scToTorus c = 1) :
    eF a.scTorus v c (localComponent F a.scTorus (finiteDecomposition F v) κ) = 1 := by
  classical
  have hS : ∀ v' ∉ ({v} : Finset (HeightOneSpectrum (𝓞 F))), Pi.mulSingle
      (M := fun v' : HeightOneSpectrum (𝓞 F) => LocalTorusH1 F (v'.adicCompletion F) a.scTorus)
      v c v' = 1 :=
    fun v' hv' => by rw [Pi.mulSingle_eq_of_ne (by simpa using hv' : v' ≠ v)]
  obtain ⟨b, hb, z, hz, hbz, hvar, hbF, hbR⟩ := exists_variation hLoc a {v} (Pi.mulSingle v c) 1
    hS (fun v' => by
      by_cases h : v' = v
      · subst h
        rw [Pi.mulSingle_eq_same]
        exact hc
      · rw [Pi.mulSingle_eq_of_ne h, map_one])
    (fun w => map_one _)
  have h := hprod b hb z hz hbz {v} _ _ hbF hbR hS κ
  have hR : ∏ᶠ w, eR a.scTorus w ((1 : ∀ w : {w : NumberField.InfinitePlace F // w.IsReal},
      LocalTorusH1 F w.1.Completion a.scTorus) w)
      (localComponent F a.scTorus (realDecomposition F w) κ) = 1 :=
    finprod_eq_one_of_forall_eq_one fun w => by rw [Pi.one_apply, map_one, MonoidHom.one_apply]
  rw [hκ _ hvar, Finset.prod_singleton, Pi.mulSingle_eq_same, hR, mul_one] at h
  exact h.symm

/-- A character which is trivial on all torus variations pairs trivially at a real place
with every local class of `T₁` which becomes trivial in `T`. -/
theorem realPairing_eq_one (hLoc : AdelicTorusLocalizationStatement) (a : Choice F G)
    {eF : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (v : HeightOneSpectrum (𝓞 F)),
      LocalTorusH1 F (v.adicCompletion F) T →*
        (LocalComponents F T (finiteDecomposition F v) →* ℂˣ)}
    {eR : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F)))
      (w : {w : NumberField.InfinitePlace F // w.IsReal}),
      LocalTorusH1 F w.1.Completion T →* (LocalComponents F T (realDecomposition F w) →* ℂˣ)}
    {e : TorusAdeleH1 F a.scTorus ≃* (Components (geometricAction F a.scTorus) →* ℂˣ)}
    (hprod : ProductFormula eF eR a.scTorus e) (κ : fixedDual (scAction a))
    (hκ : ∀ y, IsTorusVariation a y → e y (component (scAction a) κ) = 1)
    (w : {w : NumberField.InfinitePlace F // w.IsReal}) (c : LocalTorusH1 F w.1.Completion a.scTorus)
    (hc : localMap w.1.Completion a.scToTorus c = 1) :
    eR a.scTorus w c (localComponent F a.scTorus (realDecomposition F w) κ) = 1 := by
  classical
  have hS : ∀ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 F))),
      (1 : ∀ v : HeightOneSpectrum (𝓞 F), LocalTorusH1 F (v.adicCompletion F) a.scTorus) v = 1 :=
    fun _ _ => rfl
  obtain ⟨b, hb, z, hz, hbz, hvar, hbF, hbR⟩ := exists_variation hLoc a ∅ 1 (Pi.mulSingle w c)
    hS (fun v => map_one _) (fun w' => by
      by_cases h : w' = w
      · subst h
        rw [Pi.mulSingle_eq_same]
        exact hc
      · rw [Pi.mulSingle_eq_of_ne h, map_one])
  have h := hprod b hb z hz hbz ∅ _ _ hbF hbR hS κ
  rw [hκ _ hvar, Finset.prod_empty, one_mul,
    finprod_eq_single _ w (fun w' hw' => by
      rw [Pi.mulSingle_eq_of_ne hw', map_one, MonoidHom.one_apply]),
    Pi.mulSingle_eq_same] at h
  exact h.symm

end Pairing

section Main

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Converse direction: an adelic class of `T₁` which pairs trivially with the Kottwitz group
is a torus variation. A character `χ` of the finite group `H¹(F, T₁(F̄ ⊗ 𝔸)/T₁(F̄))` trivial on
the variations is, through the global isomorphism, evaluation at the component of some `κ`;
`κ` lies in the Kottwitz group by the local liftability criteria, so `χ` is trivial on `y`. -/
theorem isTorusVariation_of_hasAdelicTorusValue (hGTN : GlobalTorusTateNakayamaStatement)
    (hLoc : AdelicTorusLocalizationStatement) (hComp : AdelicTorusLocalCompatibilityStatement)
    (a : Choice F G) (y : TorusAdeleH1 F a.scTorus)
    (hy : ∀ κ : kottwitzGroup a, HasAdelicTorusValue F a.scTorus y κ.val 1) :
    IsTorusVariation a y := by
  obtain ⟨hfin, e, he, -⟩ := hGTN F a.scTorus a.scPreimage_isTorus
  have := hfin
  obtain ⟨eF, eR, hbij, hnatF, hnatR, hprod⟩ := hComp F
  have hprod₁ : ProductFormula eF eR a.scTorus e := hprod a.scTorus a.scPreimage_isTorus e he
  have : Module.Finite ℤ (a.scLattice (AlgebraicClosure F)) :=
    (isSplitTorus_baseChange_of_isSepClosure a.scTorus a.scPreimage_isTorus).finite_cocharacterLattice
  have : Finite (Components (scAction a)) := (componentDuality (scAction a)).2.1
  refine mem_of_forall_character (variationSubgroup a) y fun χ hχ => ?_
  obtain ⟨q, hq⟩ := exists_eval (χ.comp e.symm.toMonoidHom)
  obtain ⟨κ, rfl⟩ : ∃ κ, component (scAction a) κ = q := QuotientGroup.mk'_surjective _ q
  have hχe : ∀ x, χ x = e x (component (scAction a) κ) := fun x => by
    rw [← hq (e x), MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  have hκ : ∀ y', IsTorusVariation a y' → e y' (component (scAction a) κ) = 1 :=
    fun y' hy' => (hχe y').symm.trans (hχ y' hy')
  have hmem : κ ∈ kottwitzGroup a := Subgroup.mem_inf.mpr
    ⟨Subgroup.mem_iInf.mpr fun v => mem_liftableAt ((PlaceEmbeddings.standard F).finite v)
      (fun T => eF T v) (hnatF v) a ((hbij a.scTorus a.scPreimage_isTorus).1 v)
      ((hbij a.torus a.isMaximal.1).1 v) κ (finitePairing_eq_one hLoc a hprod₁ κ hκ v),
     Subgroup.mem_iInf.mpr fun w => mem_liftableAt ((PlaceEmbeddings.standard F).infinite w.1)
      (fun T => eR T w) (hnatR w) a ((hbij a.scTorus a.scPreimage_isTorus).2 w)
      ((hbij a.torus a.isMaximal.1).2 w) κ (realPairing_eq_one hLoc a hprod₁ κ hκ w)⟩
  rw [hχe]
  exact (he y κ 1).mpr (hy ⟨κ, hmem⟩)

end Main

end TorusVariationProof

open TorusVariationProof in
/-- `TorusVariationStatement` holds under the localization and local compatibility statements
for adelic torus cohomology. -/
theorem torusVariation_of_localization (hLoc : AdelicTorusLocalizationStatement)
    (hComp : AdelicTorusLocalCompatibilityStatement) : TorusVariationStatement := by
  intro hGTN F _ _ G a _ _ _ y
  exact ⟨fun hy κ => hasAdelicTorusValue_of_isTorusVariation hGTN hLoc hComp a y hy κ,
    isTorusVariation_of_hasAdelicTorusValue hGTN hLoc hComp a y⟩

/-- Under global Tate–Nakayama duality the torus variations form the annihilator of
the Kottwitz group. -/
theorem torusVariation : TorusVariationStatement :=
  torusVariation_of_localization adelicTorusLocalization adelicTorusLocalCompatibility

end Langlands.Stabilization.Elliptic
