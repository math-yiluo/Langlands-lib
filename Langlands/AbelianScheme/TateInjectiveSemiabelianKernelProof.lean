import Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement
import Langlands.AbelianScheme.Tate.SplitTorusPrimeAdic
import Langlands.AbelianScheme.Tate.PrimeAdicExactness
import Langlands.AbelianScheme.CommutativeChevalleyProof
import Langlands.AbelianScheme.SplitTorusAbelianHomZero
import Langlands.GroupScheme.Nilpotent.PerfectFieldProductProof
import Langlands.GroupScheme.Rational.PositiveCharacteristicTorusPower
import Langlands.GroupScheme.Torus.SeparablyClosedSplitting
import Langlands.GroupScheme.Torus.SplittingAssembly
import Langlands.GroupScheme.Rational.CharacterLine
import Langlands.GroupScheme.FppfHomDescent
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.AlgebraicGeometry.ProperConnectedAffineConstancy
import Langlands.AlgebraicGeometry.SmoothReducedProof
import Langlands.GroupScheme.QuasiCompactComponentPowers
import Langlands.GroupScheme.ReducedSubgroup
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.CommutativeSubquotients
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Proof that a Tate-injective map to a semiabelian group detects abelian quotients -/

set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.AbelianScheme

namespace TateInjectiveSemiabelianKernel

open GroupScheme GroupScheme.Tate.PrimeAdic

section LinearAlgebra

variable {X : Type*} [AddCommGroup X] {I : Type*} [Finite I]
  {K : Type*} [Field K] {E F : Type*} [AddCommGroup E] [Module K E]
  [AddCommGroup F] [Module K F]

/-- Let `X` be an abelian group embedded in `ℤ^I` with `I` finite, and let `Λ` send each
element of `X` to a linear map `E → F`, additively, where `F` has dimension at most one. If the
maps `Λ χ` have no common nonzero kernel vector, then `E` has dimension at most `|I|`: a
`ℤ`-basis of `X` has at most `|I|` elements and the maps attached to it already separate the
vectors of `E`. -/
theorem finrank_le_of_lattice (r : X →+ (I → ℤ)) (hr : Function.Injective r)
    [FiniteDimensional K F] (hF : Module.finrank K F ≤ 1) (Λ : X →+ (E →ₗ[K] F))
    (hΛ : ∀ x : E, (∀ χ, Λ χ x = 0) → x = 0) :
    FiniteDimensional K E ∧ Module.finrank K E ≤ Nat.card I := by
  have := Fintype.ofFinite I
  let N : Submodule ℤ (I → ℤ) := LinearMap.range r.toIntLinearMap
  obtain ⟨n, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ I) N
  have hn : n ≤ Nat.card I := by
    have := (Pi.basisFun ℤ I).card_le_card_of_submodule N b
    simpa [Nat.card_eq_fintype_card] using this
  have hc : ∀ t, ∃ c : X, r c = (b t : I → ℤ) := fun t => (b t).2
  choose c hc using hc
  let Φ : E →ₗ[K] (Fin n → F) := LinearMap.pi fun t => Λ (c t)
  have hΦ : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    apply hΛ x
    intro χ
    have hmem : r χ ∈ N := ⟨χ, rfl⟩
    have hsum := b.sum_repr ⟨r χ, hmem⟩
    have hχ : χ = ∑ t, (b.repr ⟨r χ, hmem⟩ t) • c t := by
      apply hr
      rw [map_sum]
      have := congrArg Subtype.val hsum
      rw [Submodule.coe_sum] at this
      refine this.symm.trans (Finset.sum_congr rfl fun t _ => ?_)
      rw [map_zsmul, hc t]
      rfl
    rw [hχ, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [map_zsmul, LinearMap.smul_apply]
    have := congrFun hx t
    simp only [Φ, LinearMap.pi_apply, Pi.zero_apply] at this
    rw [this, smul_zero]
  have hfin : FiniteDimensional K E := FiniteDimensional.of_injective Φ hΦ
  refine ⟨hfin, ?_⟩
  calc Module.finrank K E ≤ Module.finrank K (Fin n → F) :=
        LinearMap.finrank_le_finrank_of_injective hΦ
    _ = n * Module.finrank K F := by
        rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    _ ≤ n * 1 := Nat.mul_le_mul_left n hF
    _ ≤ Nat.card I := by omega

end LinearAlgebra


section Tate

variable {S : Scheme.{u}} (T : Over S) (p : ℕ) [Fact p.Prime]

/-- The rational Tate map of a homomorphism of commutative group schemes, as an additive
function of the homomorphism. -/
def tateHom (G H : CommGroupScheme S) :
    (G ⟶ H) →+ (Rational G.toGrp T p →ₗ[ℚ_[p]] Rational H.toGrp T p) where
  toFun f := rationalMap T p (CommGroupScheme.groupHom f)
  map_zero' := rationalMap_one T p (G := G.toGrp) (H := H.toGrp)
  map_add' f g := rationalMap_mul T p (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g)

theorem tateHom_apply {G H : CommGroupScheme S} (f : G ⟶ H) :
    tateHom T p G H f = rationalMap T p (CommGroupScheme.groupHom f) := rfl

theorem tateHom_comp {G H K : CommGroupScheme S} (f : G ⟶ H) (g : H ⟶ K) :
    tateHom T p G K (f ≫ g) = (tateHom T p H K g).comp (tateHom T p G H f) :=
  rationalMap_comp T p (CommGroupScheme.groupHom f) (CommGroupScheme.groupHom g)

end Tate

section FiniteIndex

variable {S : Scheme.{u}} (T : Over S) (p : ℕ) [Fact p.Prime]
  {G H B : Grp (Over S)} [IsCommMonObj G.X] [IsCommMonObj H.X] [IsCommMonObj B.X]

/-- Let `j : H → G` be a monomorphism and `f : G → B` a homomorphism such that the `e`-th power
of every `T`-point of the kernel of `f` comes from `H`. Then `e` times every element of the
kernel of the integral Tate map of `f` comes from the integral Tate module of `H`. -/
theorem exists_map_eq_nsmul (j : H ⟶ G) [Mono j.hom.hom] (f : G ⟶ B) (e : ℕ)
    (hlift : ∀ g : T ⟶ G.X, g ≫ f.hom.hom = 1 → ∃ y : T ⟶ H.X, y ≫ j.hom.hom = g ^ e)
    (z : Integral G T p) (hz : map T p f z = 0) :
    ∃ y : Integral H T p, map T p j y = e • z := by
  have hs : ∀ n, (Additive.toMul (z.val n)).val ≫ f.hom.hom = 1 := fun n =>
    congrArg (fun w : Integral B T p => (Additive.toMul (w.val n)).val) hz
  choose y hy using fun n => hlift _ (hs n)
  have hmem : ∀ n, y n ∈ GroupScheme.Tate.levelGroup H T (p ^ n) := fun n => by
    rw [GroupScheme.Tate.mem_levelGroup]
    apply (cancel_mono j.hom.hom).mp
    rw [MonObj.pow_comp, hy, ← pow_mul, mul_comm, pow_mul,
      (GroupScheme.Tate.mem_levelGroup G T (p ^ n) _).mp (Additive.toMul (z.val n)).property, one_pow,
      MonObj.one_comp]
  refine ⟨⟨fun n => Additive.ofMul ⟨y n, hmem n⟩, fun n => ?_⟩, ?_⟩
  · apply GroupScheme.Tate.toSection_injective H T (p ^ n)
    change y (n + 1) ^ (p ^ (n + 1) / p ^ n) = y n
    apply (cancel_mono j.hom.hom).mp
    rw [MonObj.pow_comp, hy, hy, ← pow_mul, mul_comm, pow_mul]
    congr 1
    exact congrArg (fun w => (Additive.toMul w).val) (z.property n)
  · apply Subtype.ext
    funext n
    apply GroupScheme.Tate.toSection_injective G T (p ^ n)
    change y n ≫ j.hom.hom = _
    rw [hy]
    rfl

/-- Under the hypotheses of `exists_map_eq_nsmul` with `e > 0`, the kernel of the rational Tate
map of `f` lies in the image of the rational Tate map of `j`. -/
theorem mem_range_rationalMap (j : H ⟶ G) [Mono j.hom.hom] (f : G ⟶ B) (e : ℕ) (he : 0 < e)
    (hlift : ∀ g : T ⟶ G.X, g ≫ f.hom.hom = 1 → ∃ y : T ⟶ H.X, y ≫ j.hom.hom = g ^ e)
    (x : Rational G T p) (hx : rationalMap T p f x = 0) :
    x ∈ LinearMap.range (rationalMap T p j) := by
  have := padic_flat p
  have hex : Function.Exact ((LinearMap.ker (map T p f)).subtype.lTensor ℚ_[p])
      ((map T p f).lTensor ℚ_[p]) :=
    Module.Flat.lTensor_exact ℚ_[p] (LinearMap.exact_subtype_ker_map (map T p f))
  obtain ⟨w, rfl⟩ := (hex x).mp hx
  clear hx
  induction w using TensorProduct.inductionOn with
  | tmul a z =>
    obtain ⟨y, hy⟩ := exists_map_eq_nsmul T p j f e hlift z.1 z.2
    refine ⟨(a / e) ⊗ₜ y, ?_⟩
    rw [rationalMap_tmul, hy, LinearMap.lTensor_tmul, Submodule.subtype_apply,
      ← Nat.cast_smul_eq_nsmul ℤ_[p], ← TensorProduct.smul_tmul, algebra_compatible_smul ℚ_[p],
      smul_eq_mul, map_natCast, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr he.ne')]
  | add w₁ w₂ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂

end FiniteIndex

section Characters

variable {S : Scheme.{u}}

/-- A homomorphism from a product `U × T` of group schemes to a commutative group scheme is
trivial when its restrictions to both factors are trivial. -/
theorem prod_hom_eq_one {U T H : Grp (Over S)} [IsCommMonObj H.X] (f : U ⊗ T ⟶ H)
    (hU : lift (𝟙 U) 0 ≫ f = 1) (hT : lift 0 (𝟙 T) ≫ f = 1) : f = 1 := by
  apply GroupScheme.hom_ext_points
  intro Y x
  have hx : x = ((x ≫ fst U.X T.X ≫ (lift (𝟙 U) (0 : U ⟶ T)).hom.hom : Y ⟶ (U ⊗ T).X) *
      (x ≫ snd U.X T.X ≫ (lift (0 : T ⟶ U) (𝟙 T)).hom.hom : Y ⟶ (U ⊗ T).X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [MonObj.mul_comp]
      simp [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def]
    · rw [MonObj.mul_comp]
      simp [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def]
  rw [hx, MonObj.mul_comp, Category.assoc, Category.assoc, Category.assoc, Category.assoc,
    ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hU, hT]
  simp

/-- In the category of group schemes, the trivial homomorphism to a commutative group scheme
is the zero morphism. -/
theorem grp_one_eq_zero {G H : Grp (Over S)} [IsCommMonObj H.X] : (1 : G ⟶ H) = 0 := by
  apply GroupScheme.hom_ext_points
  intro Y x
  simp [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def]

end Characters

section CharacterRestriction

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- Let `π : M → A` be a flat surjective homomorphism onto an abelian variety whose kernel is
identified with a product `U × T` with `U` unipotent. A character of `M` that is trivial on the
factor `T` of the kernel is trivial: it is trivial on `U` because `U` has no nontrivial
characters, so it descends to a character of `A`, which is constant because `A` is proper,
connected and reduced while `𝔾_m` is affine. -/
theorem character_eq_zero {M : CommGroupScheme (Spec (CommRingCat.of k))}
    {A : AbelianScheme (Spec (CommRingCat.of k))} (π : M ⟶ A.toCommGroupScheme)
    [Flat (CommGroupScheme.hom π)] [Surjective (CommGroupScheme.hom π)]
    [LocallyOfFinitePresentation (CommGroupScheme.hom π)]
    {U T : GroupScheme (Spec (CommRingCat.of k))} (hU : IsUnipotent U)
    (e : (CommGroupScheme.kernel π).toGrp ≅ U ⊗ T)
    (χ : M ⟶ Gm (Spec (CommRingCat.of k)))
    (hχ : lift 0 (𝟙 T) ≫ e.inv ≫ GroupScheme.kernelι (CommGroupScheme.groupHom π) ≫
      CommGroupScheme.groupHom χ = 1) :
    χ = 0 := by
  have h1 : e.inv ≫ GroupScheme.kernelι (CommGroupScheme.groupHom π) ≫
      CommGroupScheme.groupHom χ = 1 := by
    apply prod_hom_eq_one
    · exact congrArg Additive.toMul (hU.rationalCharacter_eq_zero (Additive.ofMul
        (lift (𝟙 U) 0 ≫ e.inv ≫ GroupScheme.kernelι (CommGroupScheme.groupHom π) ≫
          CommGroupScheme.groupHom χ)))
    · simpa only [Category.assoc] using hχ
  have hK : GroupScheme.kernelι (CommGroupScheme.groupHom π) ≫ CommGroupScheme.groupHom χ = 0 := by
    rw [← Iso.hom_inv_id_assoc e (GroupScheme.kernelι (CommGroupScheme.groupHom π) ≫
      CommGroupScheme.groupHom χ), h1, grp_one_eq_zero, comp_zero]
  let χ' := FppfHomDescent.hom (CommGroupScheme.groupHom π) (CommGroupScheme.groupHom χ) hK
  have hfac : CommGroupScheme.groupHom π ≫ χ' = CommGroupScheme.groupHom χ :=
    FppfHomDescent.fac _ _ hK
  have : IsAffine (Gm (Spec (CommRingCat.of k))).X.left :=
    SplittingAssembly.isAffine_of_isTorus _ isSplitTorus_gm.isTorus
  have : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := A.X.hom)
  have : IsReduced A.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ A.X.hom
  let s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X := 1
  have hc : χ'.hom.hom = toUnit A.X ≫ s ≫ χ'.hom.hom := by
    apply Over.OverMorphism.ext
    exact Langlands.AlgebraicGeometry.affineMap_eq_constant_of_proper_connected_reduced
      A.X.hom s.left (Over.w s) χ'.hom.hom.left
  have hs : s ≫ χ'.hom.hom = 1 := MonObj.one_comp _
  apply CommGroupScheme.hom_ext_points
  intro Y x
  rw [comp_groupHom_zero, ← hfac, Grp.comp_hom_hom, ← Category.assoc, hc, comp_toUnit_assoc, hs,
    MonObj.comp_one]

end CharacterRestriction

section TorusTarget

variable (k : Type u) [Field k] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- The rational `ℓ`-adic Tate module of `𝔾_m` over an algebraically closed field `k` with
`ℓ ≠ 0` in `k` has dimension at most one. -/
theorem rational_gm_finrank (hℓ : (ℓ : k) ≠ 0) :
    FiniteDimensional ℚ_[ℓ] (Rational (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) ℓ) ∧
      Module.finrank ℚ_[ℓ]
        (Rational (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) ℓ) ≤ 1 := by
  obtain ⟨eg⟩ := nonempty_gm_integralEquiv ℓ k hℓ
  let e2 : Rational (Gm (Spec (CommRingCat.of k))).toGrp (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
      ℚ_[ℓ] ⊗[ℤ_[ℓ]] ℤ_[ℓ] := eg.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _
  refine ⟨LinearEquiv.finiteDimensional e2.symm, ?_⟩
  rw [e2.finrank_eq, Module.finrank_baseChange, Module.finrank_self]

/-- Let `M` be a smooth, quasi-compact, connected commutative group scheme over an algebraically
closed field `k`, and let `φ : M → 𝔾_m^J` be a homomorphism to a split torus whose rational
`ℓ`-adic Tate map is injective. Then every homomorphism from `M` to an abelian variety has zero
rational Tate map. -/
theorem rationalMap_eq_zero_of_torus (hℓ : (ℓ : k) ≠ 0)
    (M : CommGroupScheme (Spec (CommRingCat.of k)))
    (hsm : Smooth M.X.hom) (hqc : QuasiCompact M.X.hom) (hconn : ConnectedSpace M.X.left)
    {J : Type u} [Finite J] (φ : M ⟶ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) J)
    (hφ : Function.Injective (rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom φ)))
    (B : AbelianScheme (Spec (CommRingCat.of k))) (q : M ⟶ B.toCommGroupScheme) :
    rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom q) = 0 := by
  obtain ⟨A, π, hπsm, hπsurj, hKsm, hKaff, hKconn⟩ := commutativeChevalley k M hsm hqc hconn
  obtain ⟨U, T, -, -, -, hU, hT, ⟨e⟩⟩ :=
    (GroupScheme.nilpotentPerfectFieldProduct k (CommGroupScheme.kernel π).toGrp hKsm hKaff
      hKconn).mp (GroupScheme.isNilpotentGroupScheme_of_isCommMonObj _)
  obtain ⟨I, hI, ⟨e'⟩⟩ := GroupScheme.toriAreSplit_of_isSepClosed k T hT
  have := Fintype.ofFinite I
  have := Fintype.ofFinite J
  let ιK := GroupScheme.kernelι (CommGroupScheme.groupHom π)
  let ιT : splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I ⟶ M :=
    Additive.ofMul (e'.inv ≫ lift 0 (𝟙 T) ≫ e.inv ≫ ιK)
  -- Characters of `M` are determined by their restrictions to the torus `T`.
  have hres : ∀ χ : M ⟶ Gm (Spec (CommRingCat.of k)), ιT ≫ χ = 0 → χ = 0 := by
    intro χ hχ
    apply character_eq_zero π hU e χ
    have h := congrArg (fun f => e'.hom ≫ CommGroupScheme.groupHom f) hχ
    change e'.hom ≫ (e'.inv ≫ lift 0 (𝟙 T) ≫ e.inv ≫ ιK) ≫ CommGroupScheme.groupHom χ =
      e'.hom ≫ 1 at h
    rw [Category.assoc, Iso.hom_inv_id_assoc] at h
    rw [Category.assoc, Category.assoc] at h
    rw [h, grp_one_eq_zero, comp_zero, grp_one_eq_zero]
  -- The rank bound.
  obtain ⟨hFfin, hFle⟩ := rational_gm_finrank k ℓ hℓ
  let r : (M ⟶ Gm (Spec (CommRingCat.of k))) →+ (I → ℤ) :=
    (splitTorus.characterLatticeEquiv k I).toAddMonoidHom.comp (Preadditive.leftComp _ ιT)
  have hr : Function.Injective r := by
    rw [injective_iff_map_eq_zero]
    intro χ hχ
    apply hres
    exact (splitTorus.characterLatticeEquiv k I).map_eq_zero_iff.mp hχ
  have hΛ : ∀ x, (∀ χ, tateHom (Over.mk (𝟙 _)) ℓ M (Gm (Spec (CommRingCat.of k))) χ x = 0) →
      x = 0 := by
    intro x hx
    apply hφ
    rw [map_zero]
    have hsum : φ = ∑ i, (φ ≫ splitTorus.proj _ J i) ≫ splitTorus.single _ J i := by
      conv_lhs => rw [← Category.comp_id φ, ← splitTorus.sum_proj_comp_single]
      rw [Preadditive.comp_sum]
      simp only [Category.assoc]
    rw [← tateHom_apply, hsum, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tateHom_comp, LinearMap.comp_apply, hx, map_zero]
  obtain ⟨hfin, hle⟩ := finrank_le_of_lattice (K := ℚ_[ℓ]) r hr hFle
    (tateHom (Over.mk (𝟙 _)) ℓ M (Gm (Spec (CommRingCat.of k)))) hΛ
  -- The Tate module of the torus fills the Tate module of `M`.
  have : IsIso e'.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map e'.inv))
  have : IsIso e.inv.hom.hom := inferInstanceAs (IsIso ((Grp.forget _).map e.inv))
  have hw : (lift (0 : T ⟶ U) (𝟙 T)).hom.hom ≫ (snd U T).hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, lift_snd]; rfl
  have : Mono (lift (0 : T ⟶ U) (𝟙 T)).hom.hom := mono_of_mono_fac hw
  have : Mono (CommGroupScheme.groupHom ιT).hom.hom := by
    change Mono (e'.inv ≫ lift 0 (𝟙 T) ≫ e.inv ≫ ιK).hom.hom
    simp only [Grp.comp_hom_hom]
    infer_instance
  have hinj : Function.Injective (rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ιT)) :=
    rationalMap_injective_of_mono _ _ _
  obtain ⟨y, hy⟩ := exists_linearIndependent_rational_splitTorus ℓ k hℓ I
  have hz := hy.map' (rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ιT))
    (LinearMap.ker_eq_bot.mpr hinj)
  have hcard : Fintype.card I = Module.finrank ℚ_[ℓ]
      (Rational M.toGrp (Over.mk (𝟙 (Spec (CommRingCat.of k)))) ℓ) :=
    le_antisymm hz.fintype_card_le_finrank (by rw [← Nat.card_eq_fintype_card]; exact hle)
  have htop : LinearMap.range (rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ιT)) = ⊤ := by
    rw [eq_top_iff, ← hz.span_eq_top_of_card_eq_finrank' hcard, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨y i, rfl⟩
  -- Homomorphisms from the split torus to `B` vanish.
  have hq : ιT ≫ q = 0 := splitTorusAbelianHomZero k I B (ιT ≫ q)
  ext x
  obtain ⟨w, rfl⟩ : x ∈ LinearMap.range
      (rationalMap (Over.mk (𝟙 _)) ℓ (CommGroupScheme.groupHom ιT)) := by
    rw [htop]; trivial
  rw [LinearMap.zero_apply, ← tateHom_apply, ← tateHom_apply, ← LinearMap.comp_apply,
    ← tateHom_comp, hq, map_zero, LinearMap.zero_apply]

end TorusTarget

section KernelComponent

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G A : CommGroupScheme (Spec (CommRingCat.of k))} [Smooth G.X.hom] [IsSeparated A.X.hom]
  (f : G ⟶ A)

instance locallyOfFiniteType_kernel : LocallyOfFiniteType (CommGroupScheme.kernel f).X.hom := by
  rw [← Over.w (GroupScheme.kernelι (CommGroupScheme.groupHom f)).hom.hom]
  infer_instance

instance quasiCompact_kernel [QuasiCompact G.X.hom] :
    QuasiCompact (CommGroupScheme.kernel f).X.hom := by
  rw [← Over.w (GroupScheme.kernelι (CommGroupScheme.groupHom f)).hom.hom]
  infer_instance

/-- The reduced closed subgroup of the kernel of `f`. -/
abbrev reducedKernel : GroupScheme (Spec (CommRingCat.of k)) :=
  reducedSubgroup (CommGroupScheme.kernel f).toGrp

instance quasiCompact_reducedKernel [QuasiCompact G.X.hom] :
    QuasiCompact (reducedKernel f).X.hom := by
  rw [← Over.w (reducedSubgroupι (CommGroupScheme.kernel f).toGrp).hom.hom]
  infer_instance

/-- The inclusion of the identity component of the reduced kernel of `f` into the kernel. -/
def componentToKernel :
    finiteTypeIdentityComponent (reducedKernel f) ⟶ (CommGroupScheme.kernel f).toGrp :=
  finiteTypeIdentityComponentι (reducedKernel f) ≫ reducedSubgroupι _

instance isClosedImmersion_componentToKernel :
    IsClosedImmersion (componentToKernel f).hom.hom.left := by
  change IsClosedImmersion ((finiteTypeIdentityComponentι (reducedKernel f)).hom.hom.left ≫
    (reducedSubgroupι (CommGroupScheme.kernel f).toGrp).hom.hom.left)
  infer_instance

instance mono_componentToKernel : Mono (componentToKernel f).hom.hom :=
  Over.mono_of_mono_left _

/-- The identity component of the reduced kernel of `f`, a commutative group scheme because it
is a subgroup of `G`. -/
def kernelComponent : CommGroupScheme (Spec (CommRingCat.of k)) where
  toGrp := reducedKernelIdentityComponent (CommGroupScheme.groupHom f)
  comm := GroupScheme.isCommMonObj_of_mono (componentToKernel f)

/-- The inclusion of `kernelComponent f` into `G`. -/
def kernelComponentι : kernelComponent f ⟶ G :=
  (Additive.ofMul (componentToKernel f) : kernelComponent f ⟶ CommGroupScheme.kernel f) ≫
    CommGroupScheme.kernelι f

theorem kernelComponentι_comp : kernelComponentι f ≫ f = 0 := by
  rw [kernelComponentι, Category.assoc, CommGroupScheme.kernelι_comp, comp_zero]

instance isClosedImmersion_kernelComponentι :
    IsClosedImmersion (CommGroupScheme.groupHom (kernelComponentι f)).hom.hom.left := by
  change IsClosedImmersion ((componentToKernel f).hom.hom.left ≫
    (GroupScheme.kernelι (CommGroupScheme.groupHom f)).hom.hom.left)
  infer_instance

instance mono_kernelComponentι : Mono (CommGroupScheme.groupHom (kernelComponentι f)).hom.hom :=
  Over.mono_of_mono_left _

theorem smooth_kernelComponent : Smooth (kernelComponent f).X.hom := by
  change Smooth (finiteTypeIdentityComponent (reducedKernel f)).X.hom
  rw [← Over.w (finiteTypeIdentityComponentι (reducedKernel f)).hom.hom]
  infer_instance

theorem quasiCompact_kernelComponent [QuasiCompact G.X.hom] :
    QuasiCompact (kernelComponent f).X.hom := by
  change QuasiCompact (finiteTypeIdentityComponent (reducedKernel f)).X.hom
  rw [← Over.w (finiteTypeIdentityComponentι (reducedKernel f)).hom.hom]
  infer_instance

theorem connectedSpace_kernelComponent : ConnectedSpace (kernelComponent f).X.left :=
  IdentityComponent.FiniteType.connectedSpace_identityComponent (reducedKernel f)

/-- A fixed positive power of every `k`-point of the kernel of `f` is a `k`-point of
`kernelComponent f`: the reduced kernel is smooth and quasi-compact, so its identity component
has finite index on `k`-points, and `k`-points of the kernel lie in the reduced kernel. -/
theorem exists_pow_lift [QuasiCompact G.X.hom] :
    ∃ e : ℕ, 0 < e ∧ ∀ g : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X,
    g ≫ (CommGroupScheme.groupHom f).hom.hom = 1 →
    ∃ y : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ (kernelComponent f).X,
      y ≫ (CommGroupScheme.groupHom (kernelComponentι f)).hom.hom = g ^ e := by
  obtain ⟨e, he, h⟩ := IdentityComponent.exists_pos_pow_lift_of_isOpenImmersion (reducedKernel f)
    (finiteTypeIdentityComponentι (reducedKernel f))
  refine ⟨e, he, fun g hg => ?_⟩
  have : IsReduced (Over.mk (𝟙 (Spec (CommRingCat.of k)))).left :=
    inferInstanceAs (IsReduced (Spec (CommRingCat.of k)))
  let z := (GroupScheme.kernelPointsEquiv (CommGroupScheme.groupHom f) _).symm ⟨g, hg⟩
  have hz : z ≫ (GroupScheme.kernelι (CommGroupScheme.groupHom f)).hom.hom = g :=
    congrArg Subtype.val
      ((GroupScheme.kernelPointsEquiv (CommGroupScheme.groupHom f) _).apply_symm_apply ⟨g, hg⟩)
  have hr : ReducedSubgroup.liftOver z ≫
      (reducedSubgroupι (CommGroupScheme.kernel f).toGrp).hom.hom = z :=
    ReducedSubgroup.liftOver_fac z
  obtain ⟨y, hy⟩ := h (ReducedSubgroup.liftOver z)
  refine ⟨y, ?_⟩
  change y ≫ ((finiteTypeIdentityComponentι (reducedKernel f)).hom.hom ≫
    (reducedSubgroupι (CommGroupScheme.kernel f).toGrp).hom.hom) ≫
      (GroupScheme.kernelι (CommGroupScheme.groupHom f)).hom.hom = g ^ e
  rw [Category.assoc, ← Category.assoc y, hy, ← Category.assoc, MonObj.pow_comp, MonObj.pow_comp,
    hr, hz]

end KernelComponent

end TateInjectiveSemiabelianKernel

open TateInjectiveSemiabelianKernel GroupScheme.Tate.PrimeAdic in
/-- Let `G` be a smooth, quasi-compact, connected commutative group scheme over an algebraically
closed field `k`, let `ψ : G → G'` be a homomorphism with injective rational `ℓ`-adic Tate map
into a split semiabelian group `G'`, and let `q : G → B` be a homomorphism to an abelian variety.
Then the rational Tate map of `q` vanishes on the kernel of the rational Tate map of `ψ` followed
by the quotient map of `G'` onto its abelian part. -/
theorem tateInjectiveSemiabelianKernel : TateInjectiveSemiabelianKernelStatement.{u} := by
  intro k _ _ ℓ _ hℓ G G' hsm hqc hconn P' ψ hψ B q x hx
  have : Smooth G.X.hom := hsm
  have : QuasiCompact G.X.hom := hqc
  let T : Over (Spec (CommRingCat.of k)) := Over.mk (𝟙 _)
  let f := ψ ≫ P'.quotientMap
  obtain ⟨e, he, hlift⟩ := exists_pow_lift f
  obtain ⟨y, rfl⟩ := mem_range_rationalMap T ℓ (CommGroupScheme.groupHom (kernelComponentι f))
    (CommGroupScheme.groupHom f) e he hlift x hx
  -- The component maps into the torus of `G'`, with injective Tate map.
  have hw : (kernelComponentι f ≫ ψ) ≫ P'.quotientMap = 0 := by
    rw [Category.assoc]
    exact kernelComponentι_comp f
  let φ := CommGroupScheme.kernelLift P'.quotientMap (kernelComponentι f ≫ ψ) hw ≫
    P'.torusIso.inv
  have hφ : Function.Injective (rationalMap T ℓ (CommGroupScheme.groupHom φ)) := by
    have hinj : Function.Injective (tateHom T ℓ _ _ (kernelComponentι f ≫ ψ)) := by
      rw [tateHom_comp, LinearMap.coe_comp]
      exact hψ.comp (rationalMap_injective_of_mono _ _ _)
    have heq : kernelComponentι f ≫ ψ =
        φ ≫ P'.torusIso.hom ≫ CommGroupScheme.kernelι P'.quotientMap := by
      simp only [φ, Category.assoc, Iso.inv_hom_id_assoc, CommGroupScheme.kernelLift_ι]
    rw [heq, tateHom_comp, LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  have h0 := rationalMap_eq_zero_of_torus k ℓ hℓ (kernelComponent f) (smooth_kernelComponent f)
    (quasiCompact_kernelComponent f) (connectedSpace_kernelComponent f) φ hφ B
    (kernelComponentι f ≫ q)
  calc rationalMap T ℓ (CommGroupScheme.groupHom q)
        (rationalMap T ℓ (CommGroupScheme.groupHom (kernelComponentι f)) y) =
      tateHom T ℓ _ _ (kernelComponentι f ≫ q) y := by
        rw [tateHom_comp]
        rfl
    _ = 0 := by
        rw [tateHom_apply, h0, LinearMap.zero_apply]

end Langlands.AbelianScheme
