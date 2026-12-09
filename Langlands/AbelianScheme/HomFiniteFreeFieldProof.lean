import Langlands.AbelianScheme.FieldMultiplicationIsogenyProof
import Langlands.AbelianScheme.HomFiniteFreeFieldStatement
import Langlands.AbelianScheme.HomLocalLatticeProof
import Langlands.AbelianScheme.HomTorsionRestriction
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-! # Finite freeness of Hom over a field -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

section Lattice

variable {M : Type v} [AddCommGroup M] {V : Type w} [AddCommGroup V] [Module ℚ V]

private def latticeModMap (f : M →ₗ[ℤ] V) (W : Submodule ℚ V) (n : ℕ) :
    ModN ((W.restrictScalars ℤ).comap f) n →ₗ[ℤ] ModN M n :=
  let N := (W.restrictScalars ℤ).comap f
  (LinearMap.range (LinearMap.lsmul ℤ N n)).mapQ
    (LinearMap.range (LinearMap.lsmul ℤ M n)) N.subtype (by
      rintro _ ⟨x, rfl⟩
      exact ⟨(x : M), rfl⟩)

private theorem latticeModMap_injective (f : M →ₗ[ℤ] V) (W : Submodule ℚ V)
    {n : ℕ} (hn : 0 < n) :
    Function.Injective (latticeModMap f W n) := by
  apply (latticeModMap f W n).ker_eq_bot.mp
  apply le_antisymm ?_ bot_le
  intro q hq
  obtain ⟨x, rfl⟩ :=
    (LinearMap.range (LinearMap.lsmul ℤ ((W.restrictScalars ℤ).comap f) n)).mkQ_surjective q
  change latticeModMap f W n _ = 0 at hq
  rw [latticeModMap, Submodule.mkQ_apply, Submodule.mapQ_apply,
    Submodule.Quotient.mk_eq_zero] at hq
  obtain ⟨y, hy⟩ := hq
  change (n : ℤ) • y = (x : M) at hy
  have hyW : f y ∈ W := by
    apply (W.smul_mem_iff (Nat.cast_ne_zero.mpr hn.ne' : (n : ℚ) ≠ 0)).mp
    have hxW : f (x : M) ∈ W := x.property
    rw [← hy] at hxW
    simpa only [Nat.cast_smul_eq_nsmul, map_nsmul] using hxW
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨⟨y, hyW⟩, Subtype.ext hy⟩

private theorem finiteFree_of_finite_modN (f : M →ₗ[ℤ] V) (hf : Function.Injective f)
    {n : ℕ} (hn : 1 < n) [Finite (ModN M n)]
    (hlocal : ∀ W : Submodule ℚ V, W.FG → ((W.restrictScalars ℤ).comap f).FG) :
    Module.Free ℤ M ∧ Module.Finite ℤ M := by
  have : HasUniqueDiv V := .of_module_rat V
  have : Module.IsTorsionFree ℤ M := hf.moduleIsTorsionFree f (by simp)
  have : NeZero n := ⟨(Nat.zero_lt_of_lt hn).ne'⟩
  obtain ⟨ι, a, _, hspan, hind⟩ := exists_linearIndependent' ℚ f
  have hcard : Cardinal.mk ι ≤ (Nat.card (ModN M n) : Cardinal) := by
    apply Cardinal.card_le_of
    intro s
    let b : s → M := a ∘ ((↑) : s → ι)
    let W := Submodule.span ℚ (Set.range (f ∘ b))
    let N := (W.restrictScalars ℤ).comap f
    have : Module.Finite ℤ N := Module.Finite.of_fg (hlocal W (Submodule.fg_span
      (Set.finite_range _)))
    let c : s → N := fun i => ⟨b i, Submodule.subset_span ⟨i, rfl⟩⟩
    have hc : LinearIndependent ℤ c := by
      apply LinearIndependent.of_comp (f.comp N.subtype)
      exact (hind.comp ((↑) : s → ι) Subtype.coe_injective).restrict_scalars' ℤ
    have hmod : Nat.card (ModN N n) ≤ Nat.card (ModN M n) :=
      Nat.card_le_card_of_injective (latticeModMap f W n)
        (latticeModMap_injective f W (Nat.zero_lt_of_lt hn))
    rw [ModN.natCard_eq] at hmod
    simpa using hc.fintype_card_le_finrank.trans ((Nat.lt_pow_self hn).le.trans hmod)
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp
    (hcard.trans_lt Cardinal.natCast_lt_aleph0)
  have hW : (Submodule.span ℚ (Set.range f)).FG := by
    rw [← hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have htop : ((Submodule.span ℚ (Set.range f)).restrictScalars ℤ).comap f = ⊤ := by
    apply top_unique
    intro x _
    exact Submodule.subset_span ⟨x, rfl⟩
  have hfg := hlocal _ hW
  rw [htop] at hfg
  have : Module.Finite ℤ M := ⟨hfg⟩
  exact ⟨inferInstance, inferInstance⟩

end Lattice

section Field

variable {k : Type u} [Field k]
variable (A B : AbelianScheme (Spec (CommRingCat.of k)))

local notation "sₖ" => Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

private theorem hom_nsmul_injective_field {n : ℕ} (hn : 0 < n) :
    Function.Injective (fun f : A ⟶ B => n • f) := by
  intro f g h
  have h' : (n • 𝟙 A) ≫ f = (n • 𝟙 A) ≫ g := by
    simpa only [Preadditive.nsmul_comp, Category.id_comp] using h
  have h'' := congrArg (fun a : A ⟶ B => groupHom a) h'
  change groupHom (n • 𝟙 A) ≫ groupHom f =
    groupHom (n • 𝟙 A) ≫ groupHom g at h''
  rw [Tate.groupHom_nsmul_id] at h''
  exact congrArg Additive.ofMul
    (GroupScheme.IsogenyFactorization.hom_ext
      (GroupScheme.fieldMultiplicationIsogeny k A.toGrp A.smooth A.proper
        A.geometricallyConnected n hn) _ _ h'')

private theorem homToHom0_injective_field : Function.Injective (homToHom0 (A := A) (B := B)) := by
  intro f g h
  obtain ⟨n, hn, hfg⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq f g).mp h
  apply hom_nsmul_injective_field A B (Int.natAbs_pos.mpr hn)
  have hzero : n • (f - g) = 0 := by rw [smul_sub, hfg, sub_self]
  have hzero' : n.natAbs • (f - g) = 0 := natAbs_nsmul_eq_zero.mpr hzero
  simpa only [smul_sub, sub_eq_zero] using hzero'

private theorem field_torsionUnit {n : ℕ} (hn : (n : k) ≠ 0) :
    IsUnit (n : Γ(Spec (CommRingCat.of k), ⊤)) := by
  simpa using hn.isUnit.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

/-- Killing all geometric `n`-torsion is equivalent to divisibility by `n`
in the group of homomorphisms over the ground field. -/
theorem homTorsionRestriction_ker_algebraicClosure (n : ℕ) (hn : 0 < n) (hk : (n : k) ≠ 0) :
    LinearMap.ker (homTorsionRestriction (A := A) (B := B) (Over.mk sₖ) n) =
      LinearMap.range (LinearMap.lsmul ℤ (A ⟶ B) n) := by
  ext f
  constructor
  · intro hf
    have hz : ∀ x : Tate.Level A (Over.mk sₖ) n,
        Tate.levelMap (Over.mk sₖ) f n x = 0 := fun x => congrFun hf x
    have hker := Tate.kernel_comp_eq_one_of_levelMap_eq_zero
      torsionFiniteEtale sₖ f n hn (field_torsionUnit hk) hz
    let hnisog := multiplication_isIsogeny_of_isUnit A n (field_torsionUnit hk)
    let g : A ⟶ B :=
      Additive.ofMul (GroupScheme.IsogenyFactorization.lift hnisog (groupHom f) hker)
    have hfac : (n • 𝟙 A) ≫ g = f := by
      apply Additive.toMul.injective
      change groupHom (n • 𝟙 A) ≫ groupHom g = groupHom f
      rw [Tate.groupHom_nsmul_id]
      exact GroupScheme.IsogenyFactorization.fac hnisog (groupHom f) hker
    exact ⟨g, by simpa only [LinearMap.lsmul_apply, Nat.cast_smul_eq_nsmul,
      Preadditive.nsmul_comp, Category.id_comp] using hfac⟩
  · rintro ⟨g, rfl⟩
    change homTorsionRestriction (Over.mk sₖ) n ((n : ℤ) • g) = 0
    rw [map_smul]
    funext x
    change (n : ℤ) • Tate.levelMap (Over.mk sₖ) g n x = 0
    rw [Nat.cast_smul_eq_nsmul]
    exact GroupScheme.Tate.level_nsmul_eq_zero B.toGrp _ n _

private theorem hom_modN_finite_field (n : ℕ) (hn : 0 < n) (hk : (n : k) ≠ 0) :
    Finite (ModN (A ⟶ B) n) := by
  let R := homTorsionRestriction (A := A) (B := B) (Over.mk sₖ) n
  let hF := Langlands.AlgebraicGeometry.FiniteEtale.geometricFiberFinite sₖ
  have := Tate.level_finite sₖ hF torsionFiniteEtale A n hn (field_torsionUnit hk)
  have := Tate.level_finite sₖ hF torsionFiniteEtale B n hn (field_torsionUnit hk)
  have hfin : Finite ((A ⟶ B) ⧸ LinearMap.ker R) :=
    Finite.of_injective R.quotKerEquivRange R.quotKerEquivRange.injective
  simpa only [R, homTorsionRestriction_ker_algebraicClosure A B n hn hk] using hfin

private theorem homLocalLattice_field (V : Submodule ℚ (Hom0 A B)) (hV : V.FG) :
    ((V.restrictScalars ℤ).comap (homToHom0 (A := A) (B := B))).FG := by
  have : ConnectedSpace A.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton A.X.hom
  obtain ⟨g, hg⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension _ _
    A.X.hom inferInstance inferInstance
  cases g with
  | zero =>
      have : Subsingleton (A ⟶ B) :=
        ⟨fun f f' => (hom_eq_zero_of_relativeDimension_zero hg f).trans
          (hom_eq_zero_of_relativeDimension_zero hg f').symm⟩
      have : IsNoetherian ℤ (A ⟶ B) := isNoetherian_of_isNoetherianRing_of_finite ℤ (A ⟶ B)
      exact IsNoetherian.noetherian _
  | succ d =>
      obtain ⟨LA, hLA⟩ := GroupScheme.fieldAmpleExistence k A.toGrp inferInstance
        inferInstance inferInstance
      obtain ⟨LB, hLB⟩ := GroupScheme.fieldAmpleExistence k B.toGrp inferInstance
        inferInstance inferInstance
      exact fg_comap_homToHom0_of_homMixedEuler_pos LA LB d hg
        (fun f hf => mixedLineBundleEulerCoefficient_pullback_pos_of_ne_zero (d + 1)
          (Nat.succ_pos d) hg LA hLA LB hLB f hf) V hV

end Field

/-- The integral Hom group of abelian schemes over any field is a finite
free integer module. -/
theorem homFiniteFreeField : HomFiniteFreeFieldStatement.{u} := by
  intro k _ A B
  have h : ∃ n : ℕ, 1 < n ∧ (n : k) ≠ 0 := by
    by_cases h₂ : (2 : k) = 0
    · refine ⟨3, by decide, ?_⟩
      rw [show ((3 : ℕ) : k) = (2 : k) + 1 by norm_num, h₂, zero_add]
      exact one_ne_zero
    · exact ⟨2, by decide, by simpa using h₂⟩
  obtain ⟨n, hn, hk⟩ := h
  have := hom_modN_finite_field A B n (Nat.zero_lt_of_lt hn) hk
  exact finiteFree_of_finite_modN homToHom0 (homToHom0_injective_field A B) hn
    (homLocalLattice_field A B)

#print axioms latticeModMap_injective
#print axioms finiteFree_of_finite_modN
#print axioms hom_nsmul_injective_field
#print axioms homToHom0_injective_field
#print axioms field_torsionUnit
#print axioms homTorsionRestriction_ker_algebraicClosure
#print axioms hom_modN_finite_field
#print axioms homLocalLattice_field
#print axioms homFiniteFreeField

end Langlands.AbelianScheme
