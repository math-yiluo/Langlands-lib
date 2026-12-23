import Langlands.GroupTheory.FilteredTorsorFixedPoint
import Langlands.GroupScheme.Dynamic.UnipotentExponent
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.HomConjugacy

/-! # A fixed conjugate of a cocharacter in its unipotent orbit

Let a finite group `Γ` act on a group scheme `G` by endomorphisms `θ γ`, and let `φ` be a
cocharacter of `G` such that each `φ ≫ θ γ` is the conjugate of `φ` by a point of `U(φ)` over the
base. If the points of the unipotent subgroups over the base have exponent prime to the order of
`Γ`, and those of `U(φ)` form a solvable group, then some conjugate of `φ` by a point of `U(φ)`
over the base is fixed by every `θ γ`. Over a field of characteristic `p`, the exponent and
solvability conditions hold for affine group schemes of finite type whenever `p` does not divide
the order of `Γ`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic

section General

variable {S : Scheme.{u}} {G : GroupScheme S}

/-- A point over the base that fixes a cocharacter under conjugation lies in its
centralizer. -/
theorem mem_centralizer_of_comp_innerIso_hom_eq (χ : (Gm S).toGrp ⟶ G)
    {x : Over.mk (𝟙 S) ⟶ G.X} (h : χ ≫ (G.innerIso x).hom = χ) :
    x ∈ (centralizer χ).carrier (Over.mk (𝟙 S)) := by
  rw [mem_centralizer, orbit]
  have hfst : fst (Over.mk (𝟙 S)) (Gm S).X ≫ x =
      G.constantPoint x (Over.mk (𝟙 S) ⊗ (Gm S).X) := by
    rw [← G.constantPoint_naturality x (fst (Over.mk (𝟙 S)) (Gm S).X), constantPoint_self]
  have hs := congrArg (fun f : (Gm S).toGrp ⟶ G =>
    snd (Over.mk (𝟙 S)) (Gm S).X ≫ f.hom.hom) h
  simp only [Grp.comp_hom_hom] at hs
  rw [← Category.assoc, comp_innerIso_hom] at hs
  rw [hfst]
  have hcomm : G.constantPoint x (Over.mk (𝟙 S) ⊗ (Gm S).X) *
      (snd (Over.mk (𝟙 S)) (Gm S).X ≫ χ.hom.hom) =
      (snd (Over.mk (𝟙 S)) (Gm S).X ≫ χ.hom.hom) *
        G.constantPoint x (Over.mk (𝟙 S) ⊗ (Gm S).X) := by
    rw [← mul_inv_eq_iff_eq_mul]
    exact hs
  rw [← hcomm, mul_inv_cancel_right]

/-- Conjugation by a point of the centralizer over the base fixes the cocharacter. -/
theorem comp_innerIso_hom_eq_of_mem_centralizer (χ : (Gm S).toGrp ⟶ G)
    {x : Over.mk (𝟙 S) ⟶ G.X} (hx : x ∈ (centralizer χ).carrier (Over.mk (𝟙 S))) :
    χ ≫ (G.innerIso x).hom = χ := by
  refine hom_ext_points fun T y => ?_
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  have hT : G.constantPoint x T ∈ (centralizer χ).carrier T := by
    unfold GroupScheme.constantPoint
    exact (centralizer χ).comp_mem _ hx
  have h1 := congrArg (fun f => lift (𝟙 T) y ≫ f) ((mem_centralizer χ).mp hT)
  simp only [orbit, MonObj.comp_mul, GrpObj.comp_inv, lift_snd_assoc, lift_fst_assoc,
    Category.id_comp] at h1
  have hcomm : (y ≫ χ.hom.hom) * G.constantPoint x T = G.constantPoint x T * (y ≫ χ.hom.hom) := by
    rw [← mul_inv_eq_iff_eq_mul]
    exact h1
  rw [← hcomm, mul_inv_cancel_right]

/-- For a separated group scheme, `U(χ)` and `Z(χ)` meet trivially on points. -/
theorem eq_one_of_mem_unipotent_of_mem_centralizer [IsSeparated G.X.hom]
    (χ : (Gm S).toGrp ⟶ G) {T : Over S} {x : T ⟶ G.X} (hu : x ∈ (unipotent χ).carrier T)
    (hz : x ∈ (centralizer χ).carrier T) : x = 1 :=
  (hasLimit_of_mem_centralizer χ hz).unique χ ((mem_unipotent χ).mp hu)

/-- For a separated group scheme, conjugating a cocharacter by a point of `P(χ)` over the base
is conjugating it by a point of `U(χ)` over the base. -/
theorem exists_mem_unipotent_comp_innerIso_hom_eq [IsSeparated G.X.hom]
    (χ : (Gm S).toGrp ⟶ G) {g : Over.mk (𝟙 S) ⟶ G.X}
    (hg : g ∈ (parabolic χ).carrier (Over.mk (𝟙 S))) :
    ∃ u ∈ (unipotent χ).carrier (Over.mk (𝟙 S)),
      χ ≫ (G.innerIso g).hom = χ ≫ (G.innerIso u).hom := by
  let g' : (parabolic χ).carrier (Over.mk (𝟙 S)) := ⟨g, hg⟩
  refine ⟨g * (limit χ g')⁻¹, mul_inv_limit_mem_unipotent χ g', ?_⟩
  have hl := comp_innerIso_hom_eq_of_mem_centralizer χ (limit_mem_centralizer χ g')
  calc χ ≫ (G.innerIso g).hom = χ ≫ (G.innerIso (g * (limit χ g')⁻¹ * limit χ g')).hom := by
        rw [inv_mul_cancel_right]
    _ = χ ≫ (G.innerIso (g * (limit χ g')⁻¹)).hom := by
        rw [innerIso_mul_hom, ← Category.assoc, hl]

/-- `U(χ ≫ Int g) = g U(χ) g⁻¹` on points over the base. -/
theorem mem_unipotent_comp_innerIso_hom_iff (χ : (Gm S).toGrp ⟶ G)
    (g x : Over.mk (𝟙 S) ⟶ G.X) :
    x ∈ (unipotent (χ ≫ (G.innerIso g).hom)).carrier (Over.mk (𝟙 S)) ↔
      g⁻¹ * x * g ∈ (unipotent χ).carrier (Over.mk (𝟙 S)) := by
  rw [mem_unipotent_conj χ g (x := g⁻¹ * x * g), constantPoint_self,
    show g * (g⁻¹ * x * g) * g⁻¹ = x by group]

/-- An endomorphism of `G` composed with an inner automorphism. -/
theorem innerIso_hom_comp (f : G ⟶ G) (h : Over.mk (𝟙 S) ⟶ G.X) :
    (G.innerIso h).hom ≫ f = f ≫ (G.innerIso (h ≫ f.hom.hom)).hom := by
  refine hom_ext_points fun T x => ?_
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    comp_innerIso_hom, comp_innerIso_hom, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp]
  have hc : G.constantPoint (h ≫ f.hom.hom) T = G.constantPoint h T ≫ f.hom.hom := by
    simp only [GroupScheme.constantPoint, Category.assoc]
  rw [hc]

/-- **A fixed conjugate in the unipotent orbit.** Let `θ` be an action of a finite group `Γ`
on `G` by endomorphisms (`θ (γ * δ) = θ δ ≫ θ γ`). Suppose that raising to the power
`|Γ| * n'` is the identity on the points over the base of every `U(ψ)`, that the points of
`U(φ)` over the base form a solvable group, and that each `φ ≫ θ γ` is the conjugate of `φ` by
a point of `U(φ)` over the base. Then a conjugate of `φ` by a point of `U(φ)` over the base is
fixed by every `θ γ`. -/
theorem exists_mem_unipotent_comp_innerIso_hom_fixed [IsSeparated G.X.hom]
    {Γ : Type*} [Group Γ] [Fintype Γ] (θ : Γ → (G ⟶ G))
    (hθ : ∀ γ δ, θ (γ * δ) = θ δ ≫ θ γ) (n' : ℕ)
    (hexp : ∀ (ψ : (Gm S).toGrp ⟶ G), ∀ x ∈ (unipotent ψ).carrier (Over.mk (𝟙 S)),
      x ^ (Fintype.card Γ * n') = x)
    (φ : (Gm S).toGrp ⟶ G) (hsolv : Group.IsSolvable ((unipotent φ).carrier (Over.mk (𝟙 S))))
    (u₀ : Γ → (Over.mk (𝟙 S) ⟶ G.X))
    (hu₀ : ∀ γ, u₀ γ ∈ (unipotent φ).carrier (Over.mk (𝟙 S)))
    (hφ : ∀ γ, φ ≫ θ γ = φ ≫ (G.innerIso (u₀ γ)).hom) :
    ∃ w ∈ (unipotent φ).carrier (Over.mk (𝟙 S)), ∀ γ,
      (φ ≫ (G.innerIso w).hom) ≫ θ γ = φ ≫ (G.innerIso w).hom := by
  let θp : Γ → (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk (𝟙 S) ⟶ G.X) := fun γ =>
    { toFun := fun x => x ≫ (θ γ).hom.hom
      map_one' := MonObj.one_comp _
      map_mul' := fun x y => MonObj.mul_comp _ _ _ }
  have hint_one : ∀ ψ : (Gm S).toGrp ⟶ G, ψ ≫ (G.innerIso 1).hom = ψ := fun ψ => by
    rw [innerIso_one_hom, Category.comp_id]
  have hint_mul : ∀ (g h : Over.mk (𝟙 S) ⟶ G.X) (ψ : (Gm S).toGrp ⟶ G),
      ψ ≫ (G.innerIso (g * h)).hom = (ψ ≫ (G.innerIso h).hom) ≫ (G.innerIso g).hom :=
    fun g h ψ => by rw [innerIso_mul_hom, Category.assoc]
  have hact_mul : ∀ (γ δ : Γ) (ψ : (Gm S).toGrp ⟶ G),
      ψ ≫ θ (γ * δ) = (ψ ≫ θ δ) ≫ θ γ := fun γ δ ψ => by
    rw [hθ, Category.assoc]
  have hact_int : ∀ (γ : Γ) (h : Over.mk (𝟙 S) ⟶ G.X) (ψ : (Gm S).toGrp ⟶ G),
      (ψ ≫ (G.innerIso h).hom) ≫ θ γ = (ψ ≫ θ γ) ≫ (G.innerIso (θp γ h)).hom :=
    fun γ h ψ => by
      rw [Category.assoc, Category.assoc, innerIso_hom_comp]
      rfl
  have hU_act : ∀ (γ : Γ) (ψ : (Gm S).toGrp ⟶ G),
      ∀ x ∈ (unipotent ψ).carrier (Over.mk (𝟙 S)),
        θp γ x ∈ (unipotent (ψ ≫ θ γ)).carrier (Over.mk (𝟙 S)) :=
    fun γ ψ x hx => unipotent_le_comap ψ (θ γ) _ hx
  have hU_int : ∀ (g : Over.mk (𝟙 S) ⟶ G.X) (ψ : (Gm S).toGrp ⟶ G) (x : Over.mk (𝟙 S) ⟶ G.X),
      x ∈ (unipotent (ψ ≫ (G.innerIso g).hom)).carrier (Over.mk (𝟙 S)) ↔
        g⁻¹ * x * g ∈ (unipotent ψ).carrier (Over.mk (𝟙 S)) :=
    fun g ψ x => mem_unipotent_comp_innerIso_hom_iff ψ g x
  have hfree : ∀ (ψ : (Gm S).toGrp ⟶ G), ∀ x ∈ (unipotent ψ).carrier (Over.mk (𝟙 S)),
      ψ ≫ (G.innerIso x).hom = ψ → x = 1 := fun ψ x hx h =>
    eq_one_of_mem_unipotent_of_mem_centralizer ψ hx (mem_centralizer_of_comp_innerIso_hom_eq ψ h)
  exact Langlands.GroupTheory.exists_fixed_of_isSolvable
    (fun g ψ => ψ ≫ (G.innerIso g).hom) hint_one hint_mul (fun γ ψ => ψ ≫ θ γ) θp hact_mul
    hact_int (fun ψ => (unipotent ψ).carrier (Over.mk (𝟙 S))) hU_act hU_int hfree n' hexp φ
    hsolv u₀ hu₀ hφ

end General

section Field

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- **A fixed conjugate in the unipotent orbit, tame case.** Over a field of characteristic `p`,
let `θ` be an action of a finite group `Γ` of order prime to `p` on an affine group scheme `G`
locally of finite type. If each `φ ≫ θ γ` is the conjugate of the cocharacter `φ` by a rational
point of `U(φ)`, then a conjugate of `φ` by a rational point of `U(φ)` is fixed by every
`θ γ`. -/
theorem exists_mem_unipotent_comp_innerIso_hom_fixed_of_coprime
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (p : ℕ) [Fact p.Prime] [CharP K p]
    {Γ : Type*} [Group Γ] [Fintype Γ] (hΓ : (Fintype.card Γ).Coprime p)
    (θ : Γ → (G ⟶ G)) (hθ : ∀ γ δ, θ (γ * δ) = θ δ ≫ θ γ)
    (φ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G)
    (u₀ : Γ → (Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X))
    (hu₀ : ∀ γ, u₀ γ ∈ (unipotent φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))))
    (hφ : ∀ γ, φ ≫ θ γ = φ ≫ (G.innerIso (u₀ γ)).hom) :
    ∃ w ∈ (unipotent φ).carrier (Over.mk (𝟙 (Spec (CommRingCat.of K)))), ∀ γ,
      (φ ≫ (G.innerIso w).hom) ≫ θ γ = φ ≫ (G.innerIso w).hom := by
  obtain ⟨E, hE⟩ := exists_pow_eq_one_of_mem_unipotent (G := G) p
  have hp : 1 < p ^ (E + 1) := Nat.one_lt_pow (Nat.succ_ne_zero E) (Fact.out : p.Prime).one_lt
  obtain ⟨n', -, hn'⟩ := Nat.exists_mul_mod_eq_one_of_coprime (hΓ.pow_right (E + 1)) hp
  refine exists_mem_unipotent_comp_innerIso_hom_fixed θ hθ n' (fun ψ x hx => ?_) φ
    (isSolvable_unipotent_carrier φ _) u₀ hu₀ hφ
  have hx1 : x ^ (p ^ (E + 1)) = 1 := by
    rw [pow_succ, pow_mul, hE ψ _ x hx, one_pow]
  rw [← Nat.div_add_mod (Fintype.card Γ * n') (p ^ (E + 1)), hn', pow_add, pow_mul, hx1, one_pow,
    one_mul, pow_one]

end Field

end Langlands.GroupScheme.Dynamic
