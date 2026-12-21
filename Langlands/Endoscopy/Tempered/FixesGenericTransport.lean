import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Generic summands across an isomorphism of groups

Let `e : H ≃ₜ* G` be an isomorphism of topological groups. The `(U, χ)`-equivariant
functionals of a representation `ρ` of `G` are the `(U.comap e, χ ∘ e)`-equivariant functionals
of `ρ ∘ e`. An equivalence `Φ : R ∘ e ≅ R'` turns a finite irreducible splitting of a
representation `R'` of `H` into one of `R`. If operators `T` on `R` and `T'` on `R'` correspond
under `Φ`, and `T` fixes every generic summand of the transferred splitting, then `T'` fixes
every generic summand of the original splitting for the pulled back character. -/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Whittaker

universe g h x y v i j

section Functionals

variable {G : Type g} [Group G] {H : Type h} [Group H]
  {X : Type x} [AddCommGroup X] [Module ℂ X]

/-- The character `χ ∘ e` of the preimage `U.comap e`. -/
def comapCharacter (e : H →* G) (U : Subgroup G) (χ : U →* ℂˣ) : U.comap e →* ℂˣ :=
  χ.comp (e.subgroupComap U)

@[simp] theorem comapCharacter_apply (e : H →* G) (U : Subgroup G) (χ : U →* ℂˣ)
    (n : U.comap e) : comapCharacter e U χ n = χ ⟨e n, n.property⟩ := rfl

/-- For a surjective homomorphism `e : H →* G`, the `(U.comap e, χ ∘ e)`-functionals of
`ρ ∘ e` are the `(U, χ)`-functionals of `ρ`, with the same underlying linear form. -/
def functionalsComapEquiv (e : H →* G) (he : Function.Surjective e) (U : Subgroup G)
    (χ : U →* ℂˣ) (ρ : Representation ℂ G X) :
    functionals (U.comap e) (comapCharacter e U χ) (ρ.comp e) ≃ₗ[ℂ] functionals U χ ρ where
  toFun ℓ := ⟨ℓ.val, fun n v => by
    obtain ⟨k, hk⟩ := he n
    have hmem : k ∈ U.comap e := by
      rw [Subgroup.mem_comap, hk]
      exact n.property
    have hn : (⟨e k, hmem⟩ : U) = n := Subtype.ext hk
    subst hn
    exact ℓ.property ⟨k, hmem⟩ v⟩
  invFun ℓ := ⟨ℓ.val, fun n v => ℓ.property ⟨e n, n.property⟩ v⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem functionalsComapEquiv_val (e : H →* G) (he : Function.Surjective e)
    (U : Subgroup G) (χ : U →* ℂˣ) (ρ : Representation ℂ G X)
    (ℓ : functionals (U.comap e) (comapCharacter e U χ) (ρ.comp e)) :
    (functionalsComapEquiv e he U χ ρ ℓ).val = ℓ.val := rfl

theorem nontrivial_functionals_comap_iff (e : H →* G) (he : Function.Surjective e)
    (U : Subgroup G) (χ : U →* ℂˣ) (ρ : Representation ℂ G X) :
    Nontrivial (functionals (U.comap e) (comapCharacter e U χ) (ρ.comp e)) ↔
      Nontrivial (functionals U χ ρ) :=
  ⟨fun _ => (functionalsComapEquiv e he U χ ρ).injective.nontrivial,
    fun _ => (functionalsComapEquiv e he U χ ρ).symm.injective.nontrivial⟩

theorem finrank_functionals_comap (e : H →* G) (he : Function.Surjective e)
    (U : Subgroup G) (χ : U →* ℂˣ) (ρ : Representation ℂ G X) :
    Module.finrank ℂ (functionals (U.comap e) (comapCharacter e U χ) (ρ.comp e)) =
      Module.finrank ℂ (functionals U χ ρ) :=
  (functionalsComapEquiv e he U χ ρ).finrank_eq

end Functionals

section Transfer

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
  {X : Type x} [AddCommGroup X] [Module ℂ X] {Y : Type y} [AddCommGroup Y] [Module ℂ Y]
  {R : Representation ℂ G X} {R' : Representation ℂ H Y}

/-- A splitting of `R'` gives a splitting of `R` when `Φ : R ∘ e ≅ R'`: the summands are those
of `R'` restricted along `e.symm`, included and projected through `Φ`. -/
def Splitting.transfer (e : H ≃ₜ* G) (Φ : Representation.Equiv (R.comp e.toMonoidHom) R')
    (D : Splitting.{h, y, v, i} R') : Splitting.{g, x, v, i} R where
  I := D.I
  V := D.V
  rep a := (D.rep a).comp e.symm.toMonoidHom
  adm a := isAdmissible_comp_continuousMulEquiv (D.rep a) e.symm (D.adm a)
  irr a := (isIrreducible_comp_continuousMulEquiv_iff (D.rep a) e.symm).mpr (D.irr a)
  inc a :=
    { toLinearMap := Φ.symm.toLinearMap ∘ₗ (D.inc a).toLinearMap
      isIntertwining' := fun k => by
        apply LinearMap.ext
        intro z
        have h := LinearMap.congr_fun (Φ.symm.isIntertwining' (e.symm k)) (D.inc a z)
        have hk : (R.comp e.toMonoidHom) (e.symm k) = R k := by
          change R (e (e.symm k)) = R k
          rw [e.apply_symm_apply]
        change Φ.symm (D.inc a (D.rep a (e.symm k) z)) = R k (Φ.symm (D.inc a z))
        rw [(D.inc a).isIntertwining, ← hk]
        exact h }
  proj a :=
    { toLinearMap := (D.proj a).toLinearMap ∘ₗ Φ.toLinearMap
      isIntertwining' := fun k => by
        apply LinearMap.ext
        intro z
        have h := LinearMap.congr_fun (Φ.isIntertwining' (e.symm k)) z
        have hk : (R.comp e.toMonoidHom) (e.symm k) = R k := by
          change R (e (e.symm k)) = R k
          rw [e.apply_symm_apply]
        change D.proj a (Φ (R k z)) = D.rep a (e.symm k) (D.proj a (Φ z))
        rw [← (D.proj a).isIntertwining, ← hk]
        exact congrArg (D.proj a) h }
  retract a z := by
    change D.proj a (Φ (Φ.symm (D.inc a z))) = z
    rw [Representation.Equiv.apply_symm_apply, D.retract]
  orthogonal a b hab z := by
    change D.proj a (Φ (Φ.symm (D.inc b z))) = 0
    rw [Representation.Equiv.apply_symm_apply, D.orthogonal a b hab]
  total z := by
    change ∑ a, Φ.symm.toLinearEquiv (D.inc a (D.proj a (Φ z))) = z
    rw [← map_sum, D.total]
    exact Φ.symm_apply_apply z

@[simp] theorem Splitting.transfer_inc (e : H ≃ₜ* G) (Φ : Representation.Equiv (R.comp e.toMonoidHom) R')
    (D : Splitting.{h, y, v, i} R') (a : D.I) (z : D.V a) :
    (D.transfer e Φ).inc a z = Φ.symm (D.inc a z) := rfl

@[simp] theorem Splitting.transfer_proj (e : H ≃ₜ* G) (Φ : Representation.Equiv (R.comp e.toMonoidHom) R')
    (D : Splitting.{h, y, v, i} R') (a : D.I) (z : X) :
    (D.transfer e Φ).proj a z = D.proj a (Φ z) := rfl

end Transfer

section FixesGeneric

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
  {J : Type j}
  {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
  {Y : J → Type y} [∀ b, AddCommGroup (Y b)] [∀ b, Module ℂ (Y b)]
  {R : ∀ b, Representation ℂ G (X b)} {R' : ∀ b, Representation ℂ H (Y b)}

/-- Let `Φ b : R b ∘ e ≅ R' b` carry `T b` to `T' b`. If `T` fixes every `(U, χ)`-generic
summand of the transferred splittings, then `T'` fixes every `(U.comap e, χ ∘ e)`-generic
summand of the splittings `D`. -/
theorem fixesGeneric_of_transfer (e : H ≃ₜ* G)
    (Φ : ∀ b, Representation.Equiv ((R b).comp e.toMonoidHom) (R' b))
    (T : ∀ b, (R b).IntertwiningMap (R b)) (T' : ∀ b, (R' b).IntertwiningMap (R' b))
    (hT : ∀ b z, T' b (Φ b z) = Φ b (T b z)) (D : ∀ b, Splitting.{h, y, v, i} (R' b))
    (U : Subgroup G) (χ : U →* ℂˣ)
    (hfix : FixesGeneric T (fun b => (D b).transfer e (Φ b)) U χ) :
    FixesGeneric T' D (U.comap e.toMonoidHom) (comapCharacter e.toMonoidHom U χ) := by
  rintro ⟨b, a⟩ hgen z
  have hgen' : Generic (fun b => (D b).transfer e (Φ b)) U χ ⟨b, a⟩ := by
    change Nontrivial (functionals U χ (((D b).rep a).comp e.symm.toMonoidHom))
    have h0 := (nontrivial_functionals_comap_iff e.toMonoidHom e.surjective U χ
      (((D b).rep a).comp e.symm.toMonoidHom)).mp
    have hc : (((D b).rep a).comp e.symm.toMonoidHom).comp e.toMonoidHom = (D b).rep a := by
      ext k w
      change ((D b).rep a) (e.symm (e k)) w = ((D b).rep a) k w
      rw [e.symm_apply_apply]
    rw [hc] at h0
    exact h0 hgen
  have h : T b ((Φ b).symm ((D b).inc a z)) = (Φ b).symm ((D b).inc a z) :=
    hfix ⟨b, a⟩ hgen' z
  calc T' b ((D b).inc a z)
      = T' b (Φ b ((Φ b).symm ((D b).inc a z))) := by
        rw [Representation.Equiv.apply_symm_apply]
    _ = Φ b (T b ((Φ b).symm ((D b).inc a z))) := hT b _
    _ = (D b).inc a z := by
        rw [h, Representation.Equiv.apply_symm_apply]

end FixesGeneric

end Langlands.Endoscopy.Tempered
