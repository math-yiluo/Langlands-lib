import Langlands.AbelianScheme.VirtualFrobeniusPower
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange

/-! # Iterated relative Frobenius on the base change of a model -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

open ConnectedEtaleRationalHomDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {S T : Scheme.{u}} (φ : S ⟶ S) (b : S ⟶ T)

/-- The map to the original base after pulling back \(n\) times along `φ`. -/
def iteratedBaseMap : ℕ → (S ⟶ T)
  | 0 => b
  | n + 1 => φ ≫ iteratedBaseMap n

/-- Successive base changes identify with the pullback along the iterated
composite to the original base. -/
def baseChangeIterateIso (A : AbelianScheme T) :
    (n : ℕ) → baseChangeIterate φ ((baseChange b).obj A) n ≅
      (baseChange (iteratedBaseMap φ b n)).obj A
  | 0 => Iso.refl _
  | n + 1 => ((baseChange φ).mapIso (baseChangeIterateIso A n)).trans
      (baseChangeCompIso (iteratedBaseMap φ b n) φ A).symm

private theorem baseChangeMap_comp_baseChangeCompIso_inv_fst
    (c : S ⟶ T) (A : AbelianScheme T) {Y : AbelianScheme S}
    (e : Y ⟶ (baseChange c).obj A) :
    hom ((baseChange φ).map e ≫ (baseChangeCompIso c φ A).inv) ≫
        pullback.fst A.X.hom (φ ≫ c) =
      pullback.fst Y.X.hom φ ≫ hom e ≫ pullback.fst A.X.hom c := by
  let e' := hom ((baseChange φ).map e)
  let i := hom (baseChangeCompIso c φ A).inv
  let pr := pullback.fst A.X.hom c
  let pr' := pullback.fst ((baseChange c).obj A).X.hom φ
  let q := pullback.fst Y.X.hom φ
  calc
    _ = e' ≫ i ≫ pullback.fst A.X.hom (φ ≫ c) := Category.assoc _ _ _
    _ = e' ≫ pr' ≫ pr := congrArg (fun z => e' ≫ z) (hom_baseChangeCompIso_inv_fst c φ A)
    _ = (e' ≫ pr') ≫ pr := (Category.assoc _ _ _).symm
    _ = (q ≫ hom e) ≫ pr := congrArg (fun z => z ≫ pr) (hom_baseChange_map_fst φ e)
    _ = _ := Category.assoc _ _ _

private theorem baseChangeIterateIso_succ_fst (A : AbelianScheme T) (n : ℕ) :
    hom (baseChangeIterateIso φ b A (n + 1)).hom ≫
      pullback.fst A.X.hom (iteratedBaseMap φ b (n + 1)) =
    pullback.fst (baseChangeIterate φ ((baseChange b).obj A) n).X.hom φ ≫
      hom (baseChangeIterateIso φ b A n).hom ≫ pullback.fst A.X.hom (iteratedBaseMap φ b n) :=
  baseChangeMap_comp_baseChangeCompIso_inv_fst φ _ _ (baseChangeIterateIso φ b A n).hom

variable {p : ℕ} [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)
    (m : ℕ) (hφ : φ = S.iterateFrobenius Fact.out hS m)

private theorem comp_iterateFrobenius_projection
    {X Y Z : Scheme.{u}} (r : X ⟶ Y) (e : Y ⟶ Z) (q : X ⟶ Z)
    (hX : (p : Γ(X, ⊤)) = 0) (hY : (p : Γ(Y, ⊤)) = 0) (j k : ℕ)
    (h : r ≫ e = X.iterateFrobenius Fact.out hX j ≫ q) :
    r ≫ Y.iterateFrobenius Fact.out hY k ≫ e =
      X.iterateFrobenius Fact.out hX (j + k) ≫ q := by
  rw [← Category.assoc, Scheme.comp_iterateFrobenius, Category.assoc, h,
    ← Category.assoc, ← Scheme.iterateFrobenius_add, Nat.add_comm k]

/-- The first projection of the iterated relative Frobenius is the
corresponding absolute Frobenius iterate followed by the model projection. -/
theorem relativeFrobeniusIterate_fst (A : AbelianScheme T) (n : ℕ) :
    hom (relativeFrobeniusIterate φ hS m hφ ((baseChange b).obj A) n) ≫
      hom (baseChangeIterateIso φ b A n).hom ≫
        pullback.fst A.X.hom (iteratedBaseMap φ b n) =
    ((baseChange b).obj A).X.left.iterateFrobenius Fact.out
      (Scheme.IsOfCharacteristic.of_hom hS ((baseChange b).obj A).X.hom) (m * n) ≫
        pullback.fst A.X.hom b := by
  let X := (baseChange b).obj A
  induction n with
  | zero =>
    change 𝟙 X.X.left ≫ 𝟙 X.X.left ≫ pullback.fst A.X.hom b =
      X.X.left.iterateFrobenius Fact.out _ (m * 0) ≫ pullback.fst A.X.hom b
    rw [mul_zero, Scheme.iterateFrobenius_zero, Category.id_comp]
  | succ n ih =>
    let Y := baseChangeIterate φ X n
    let r := relativeFrobeniusIterate φ hS m hφ X n
    let r₁ := relativeFrobenius Fact.out hS m hφ Y
    let pr := pullback.fst A.X.hom (iteratedBaseMap φ b n)
    let e := hom (baseChangeIterateIso φ b A n).hom
    let e₁ := hom (baseChangeIterateIso φ b A (n + 1)).hom
    let pr₁ := pullback.fst A.X.hom (iteratedBaseMap φ b (n + 1))
    have hr : hom r ≫ e ≫ pr =
        X.X.left.iterateFrobenius Fact.out
          (Scheme.IsOfCharacteristic.of_hom hS X.X.hom) (m * n) ≫
          pullback.fst A.X.hom b := ih
    have hproj : e₁ ≫ pr₁ = pullback.fst Y.X.hom φ ≫ e ≫ pr :=
      baseChangeIterateIso_succ_fst φ b A n
    have hrel : hom r₁ ≫ e₁ ≫ pr₁ =
        Y.X.left.iterateFrobenius Fact.out (Scheme.IsOfCharacteristic.of_hom hS Y.X.hom) m ≫
          e ≫ pr := by
      calc
        _ = hom r₁ ≫ (pullback.fst Y.X.hom φ ≫ e ≫ pr) :=
          congrArg (fun t => hom r₁ ≫ t) hproj
        _ = (hom r₁ ≫ pullback.fst Y.X.hom φ) ≫ e ≫ pr :=
          (Category.assoc _ _ _).symm
        _ = _ := congrArg (fun t => t ≫ e ≫ pr) (relativeFrobenius_fst Fact.out hS m hφ Y)
    change (hom r ≫ hom r₁) ≫ e₁ ≫ pr₁ = _
    calc
      _ = hom r ≫ hom r₁ ≫ e₁ ≫ pr₁ := Category.assoc _ _ _
      _ = hom r ≫
          Y.X.left.iterateFrobenius Fact.out (Scheme.IsOfCharacteristic.of_hom hS Y.X.hom) m ≫
            e ≫ pr := congrArg (fun t => hom r ≫ t) hrel
      _ = _ := by
        rw [Nat.mul_succ]
        exact comp_iterateFrobenius_projection (hom r) (e ≫ pr) (pullback.fst A.X.hom b)
          _ _ (m * n) m hr

/-- Identification of the iterated twist with the original base change
when the iterated base map fixes the field of definition. -/
def baseChangeIterateFixedIso (A : AbelianScheme T) (n : ℕ)
    (hn : iteratedBaseMap φ b n = b) :
    baseChangeIterate φ ((baseChange b).obj A) n ≅ (baseChange b).obj A :=
  (baseChangeIterateIso φ b A n).trans
    (eqToIso (congrArg (fun d => (baseChange d).obj A) hn))

private theorem baseChangeIterateFixedIso_fst (A : AbelianScheme T) (n : ℕ)
    (hn : iteratedBaseMap φ b n = b) :
    hom (baseChangeIterateFixedIso φ b A n hn).hom ≫ pullback.fst A.X.hom b =
      hom (baseChangeIterateIso φ b A n).hom ≫
        pullback.fst A.X.hom (iteratedBaseMap φ b n) := by
  rw [baseChangeIterateFixedIso, Iso.trans_hom, hom_comp, Category.assoc, eqToIso.hom,
    hom_eqToHom_fst hn]

include hφ in
private theorem iteratedBaseMap_eq_frobenius_comp (n : ℕ) :
    iteratedBaseMap φ b n = S.iterateFrobenius Fact.out hS (m * n) ≫ b := by
  induction n with
  | zero => rw [iteratedBaseMap, mul_zero, Scheme.iterateFrobenius_zero, Category.id_comp]
  | succ n ih =>
    rw [iteratedBaseMap, ih, hφ, ← Category.assoc, ← Scheme.iterateFrobenius_add,
      Nat.mul_succ, Nat.add_comm m]

section FiniteField

variable {F : Type u} [Field F] [Finite F] (b₀ : S ⟶ Spec (.of F))

include hφ in
/-- The iterated pullback fixes the map to a finite field when the total
Frobenius exponent is a multiple of that field's degree over its prime field. -/
theorem iteratedBaseMap_eq_of_finiteField
    (n d a : ℕ) (hpF : ringChar F = p) (hcard : Nat.card F = p ^ a)
    (hexp : a * d = m * n) : iteratedBaseMap φ b₀ n = b₀ := by
  let t := 𝟙 (Spec (.of F))
  have ht : (p : Γ(Spec (.of F), ⊤)) = 0 := hpF ▸ t.natCast_ringChar_eq_zero
  rw [iteratedBaseMap_eq_frobenius_comp φ b₀ hS m hφ n,
    ← Scheme.comp_iterateFrobenius Fact.out b₀ ht hS,
    ← hexp, ← t.absoluteFrobenius_eq_iterateFrobenius d Fact.out ht a hcard]
  exact (congrArg (fun w => b₀ ≫ w) (Scheme.Hom.absoluteFrobenius_spec d)).trans
    (Category.comp_id _)

/-- Closing the relative Frobenius iterate along a finite model gives
the power of genuine Frobenius with the same absolute exponent. -/
theorem relativeFrobeniusIterate_comp_fixedIso (A : AbelianScheme (Spec (.of F)))
    (n d a : ℕ) (hn : iteratedBaseMap φ b₀ n = b₀)
    (hpF : ringChar F = p) (hcard : Nat.card F = p ^ a) (hexp : a * d = m * n) :
    relativeFrobeniusIterate φ hS m hφ ((baseChange b₀).obj A) n ≫
      (baseChangeIterateFixedIso φ b₀ A n hn).hom =
    (baseChange b₀).map ((fieldFrobenius A) ^ d).asHom := by
  let X := (baseChange b₀).obj A
  let f := relativeFrobeniusIterate φ hS m hφ X n
  let e := (baseChangeIterateFixedIso φ b₀ A n hn).hom
  let g := (baseChange b₀).map ((fieldFrobenius A) ^ d).asHom
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  change hom (f ≫ e) = hom g
  apply pullback.hom_ext
  · have hc : (p : Γ(A.X.left, ⊤)) = 0 := hpF ▸ A.X.hom.natCast_ringChar_eq_zero
    change hom (f ≫ e) ≫ pullback.fst A.X.hom b₀ = hom g ≫ pullback.fst A.X.hom b₀
    rw [hom_comp, Category.assoc, baseChangeIterateFixedIso_fst,
      relativeFrobeniusIterate_fst, hom_baseChange_map_fst, hom_fieldFrobenius_pow,
      A.X.hom.absoluteFrobenius_eq_iterateFrobenius d Fact.out hc a hcard, hexp]
    exact (Scheme.comp_iterateFrobenius _ (pullback.fst A.X.hom b₀) _ _ _).symm
  · exact (Over.w (groupHom (f ≫ e)).hom.hom).trans
      (Over.w (groupHom g).hom.hom).symm

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

/-- At an exponent fixing the field of definition, a power of virtual
Frobenius differs from the corresponding power of genuine Frobenius by
a prime-local automorphism of the base-changed abelian scheme. -/
theorem exists_virtualFrobeniusP_pow_factor (A : AbelianScheme (Spec (.of F)))
    (v : loc ((baseChange φ).obj ((baseChange b₀).obj A)) ≅ loc ((baseChange b₀).obj A))
    (n d a : ℕ) (hpF : ringChar F = p) (hcard : Nat.card F = p ^ a)
    (hexp : a * d = m * n) :
    ∃ c : loc ((baseChange b₀).obj A) ≅ loc ((baseChange b₀).obj A),
      virtualFrobeniusP φ hS m hφ v ^ n =
        End.of c.hom *
          endToEndP p ((baseChange b₀).obj A)
            (End.of ((baseChange b₀).map ((fieldFrobenius A) ^ d).asHom)) := by
  let X := (baseChange b₀).obj A
  let Y := baseChangeIterate φ X n
  let r := relativeFrobeniusIterate φ hS m hφ X n
  let u := virtualTwistIterateIso φ v n
  let hn := iteratedBaseMap_eq_of_finiteField φ hS m hφ b₀ n d a hpF hcard hexp
  let i := baseChangeIterateFixedIso φ b₀ A n hn
  let c := ((CoefficientExtension.inclusion (PrimeLocalIntegers p)).mapIso i).symm.trans u
  have h : r ≫ i.hom = (baseChange b₀).map ((fieldFrobenius A) ^ d).asHom :=
    relativeFrobeniusIterate_comp_fixedIso φ hS m hφ b₀ A n d a hn hpF hcard hexp
  refine ⟨c, End.ext ?_⟩
  rw [virtualFrobeniusP_pow_asHom, endP_mul, endToEndP_apply]
  change compP p X Y X (homToHomP p r) u.hom =
    compP p X X X (homToHomP p ((baseChange b₀).map ((fieldFrobenius A) ^ d).asHom))
      (compP p X Y X (homToHomP p i.inv) u.hom)
  rw [← h, ← compP_assoc, compP_homToHomP, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end FiniteField

end Langlands.AbelianScheme
