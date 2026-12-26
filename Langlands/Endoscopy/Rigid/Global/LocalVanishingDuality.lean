import Langlands.Endoscopy.Rigid.Global.LocalVanishingCharacters
import Langlands.Endoscopy.Rigid.Global.LocalVanishingStatement
import Langlands.Endoscopy.Rigid.Global.GeometricLocalization
import Langlands.Endoscopy.Rigid.LevelCartierDual
import Langlands.GaloisCohomology.Global.PoitouTate.LocalDuality
import Langlands.GaloisCohomology.Global.RealPlaces.LocalDuality
import Langlands.Cohomology.Profinite.CrossedHomomorphisms
import Langlands.Cohomology.Profinite.Duality.Pairing
import Langlands.Cohomology.Profinite.Dimension.Procyclic

/-! # Local vanishing at the finite levels by duality

Kaletha, *Global rigid inner forms*, proof of Proposition 3.4.5 at a finite level.
For a place `v` and an index `i`, the characters `M ι i`, with `Γ_v` acting through
the decomposition map, form a finite smooth module whose Cartier dual is the group
of local geometric points `Hom(M ι i, F̄_vˣ)`; through the chosen embedding these
are the global geometric points `LevelPoints ι i F̄`.

A continuous crossed homomorphism `c` of `Γ_v` into the global rigid band gives at
every level `i` a class in `H¹(Γ_v, Hom(M ι i, F̄_vˣ))`. Its cup product with any
class of `H¹(Γ_v, M ι i)` vanishes: the latter becomes trivial after inflation to a
higher level `j` (`exists_inflate_eq_smul_sub_self`), while the former is the
restriction along the inflation of the class at level `j`, and the cup product is
natural. By local Tate duality at finite places
(`GaloisCohomology.PoitouTate.localTateDualityStatement`) and its real analogue
(`GaloisCohomology.realLocalDuality`), the class vanishes; at complex places the
local Galois group is trivial. Hence the image of `c` at every finite level is a
coboundary.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory NumberField IsDedekindDomain Galois Langlands.ProfiniteCohomology
  Langlands.GaloisCohomology Langlands.ClassFieldTheory.Local

universe u

section Abstract

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A class of `H¹` of a dual module is zero if the cup product with it is a perfect test and
every class of `H¹` of the module dies under a map whose dual carries some class to it. -/
theorem eq_zero_of_forall_coeffMap_eq_zero (D A : Rep.{u} k G) [IsSmoothRep D] [IsSmoothRep A]
    [IsSmoothRep (dualRep D A)] (γ : cohomology (dualRep D A) 1)
    (hinj : (∀ x : cohomology A 1,
      cupPairing (evalPairing D A) (show 1 + 1 = 2 from rfl) x γ = 0) → γ = 0)
    (hdies : ∀ x : cohomology A 1, ∃ (B : Rep.{u} k G) (_ : IsSmoothRep B)
      (_ : IsSmoothRep (dualRep D B)) (f : A ⟶ B) (γ' : cohomology (dualRep D B) 1),
        coeffMap f 1 x = 0 ∧ coeffMap (dualMap D f) 1 γ' = γ) :
    γ = 0 := by
  apply hinj
  intro x
  obtain ⟨B, _, _, f, γ', hfx, hγ'⟩ := hdies x
  rw [← hγ', ← cupPairing_evalPairing_cohomologyMap D, hfx, map_zero, LinearMap.zero_apply]

end Abstract

theorem smul_eq_self_of_mem {G : Type*} [Group G] {L : Subgroup G} [L.Normal] {g : G}
    (hg : g ∈ L) (θ : G ⧸ L) : g • θ = θ := by
  obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective θ
  change ((g * ρ : G) : G ⧸ L) = ρ
  rw [QuotientGroup.eq]
  have := ‹L.Normal›.conj_mem g⁻¹ (inv_mem hg) ρ⁻¹
  simpa [mul_assoc] using this

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

/-- The characters of a finite level as a multiplicative group, with the local Galois group
at `v` acting through the decomposition map. -/
@[nolint unusedArguments]
def LocalCharacters (i : Index F) (_v : Place F) : Type u := Multiplicative (M ι i)

namespace LocalCharacters

variable (i : Index F) (v : Place F)

instance : CommGroup (LocalCharacters ι i v) := inferInstanceAs (CommGroup (Multiplicative (M ι i)))

instance : Finite (LocalCharacters ι i v) := inferInstanceAs (Finite (Multiplicative (M ι i)))

instance : MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v)
    (LocalCharacters ι i v) where
  smul σ x := Multiplicative.ofAdd (decomp ι v σ • Multiplicative.toAdd x)
  one_smul x := by
    change Multiplicative.ofAdd (decomp ι v 1 • Multiplicative.toAdd x) = x
    rw [map_one, one_smul]
    rfl
  mul_smul σ τ x := by
    change Multiplicative.ofAdd (decomp ι v (σ * τ) • Multiplicative.toAdd x) =
      Multiplicative.ofAdd (decomp ι v σ • (decomp ι v τ • Multiplicative.toAdd x))
    rw [map_mul, mul_smul]
  smul_mul σ x y := by
    change Multiplicative.ofAdd (decomp ι v σ •
        (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd (decomp ι v σ • Multiplicative.toAdd x) *
        Multiplicative.ofAdd (decomp ι v σ • Multiplicative.toAdd y)
    rw [smul_add]
    rfl
  smul_one σ := by
    change Multiplicative.ofAdd (decomp ι v σ • (0 : M ι i)) = Multiplicative.ofAdd 0
    rw [smul_zero]

/-- The local character module of a finite level. -/
abbrev rep : Rep.{u} IntegerScalars.{u} Gal(AlgebraicClosure (Completion v)/Completion v) :=
  mulRep (G := Gal(AlgebraicClosure (Completion v)/Completion v)) (LocalCharacters ι i v)

/-- A character as an element of the local character module. -/
def ofChar (φ : M ι i) : rep ι i v :=
  Additive.ofMul (Multiplicative.ofAdd φ : LocalCharacters ι i v)

theorem ofChar_surjective : Function.Surjective (ofChar ι i v) := fun a =>
  ⟨Multiplicative.toAdd (show Multiplicative (M ι i) from
    Additive.toMul (show Additive (LocalCharacters ι i v) from a)), rfl⟩

instance finite_rep : Finite (rep ι i v) :=
  Finite.of_equiv (LocalCharacters ι i v) (Additive.ofMul (α := LocalCharacters ι i v))

theorem rep_ρ_ofChar (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) (φ : M ι i) :
    (rep ι i v).ρ σ (ofChar ι i v φ) = ofChar ι i v (decomp ι v σ • φ) :=
  rfl

instance isSmoothRep : IsSmoothRep (rep ι i v) := by
  refine IsSmoothRep.of_isOpen_stabilizer _ fun a => Subgroup.isOpen_mono
    (H₁ := ((i.atPlace ι v).subgroup : Subgroup Gal(AlgebraicClosure (Completion v)/Completion v)))
    (fun σ hσ => ?_) (i.atPlace ι v).subgroup.isOpen
  have hσ' : decomp ι v σ ∈ (i.level.subgroup : Subgroup Gal(AlgebraicClosure F/F)) := hσ
  have key : ∀ φ : M ι i, decomp ι v σ • φ = φ := fun φ => Subtype.ext <| funext fun w =>
    funext fun θ => congrArg (φ.val w) (smul_eq_self_of_mem (inv_mem hσ') θ)
  obtain ⟨φ, rfl⟩ := ofChar_surjective ι i v a
  change ofChar ι i v (decomp ι v σ • φ) = ofChar ι i v φ
  rw [key]

variable {ι v} in
/-- Inflation of characters as a morphism of local character modules. -/
def inflHom {i j : Index F} (h : i ≤ j) : rep ι i v ⟶ rep ι j v :=
  Rep.ofHom ⟨uliftIntLinearMap (A := Additive (LocalCharacters ι i v))
      (B := Additive (LocalCharacters ι j v)) (inflate ι h), fun σ => by
    ext x
    exact inflate_smul h (decomp ι v σ) _⟩

theorem inflHom_ofChar {i j : Index F} (h : i ≤ j) (φ : M ι i) :
    (inflHom (v := v) h).hom (ofChar ι i v φ) = ofChar ι j v (inflate ι h φ) :=
  rfl

/-- The Cartier dual of the local character module. -/
abbrev dual : Rep.{u} IntegerScalars.{u} Gal(AlgebraicClosure (Completion v)/Completion v) :=
  cartierDual (Completion v) (AlgebraicClosure (Completion v)) (rep ι i v)

/-- A global geometric point of a finite level as an element of the Cartier dual of the
local character module. -/
def toDual (x : LevelPoints ι i (AlgebraicClosure F)) : dual ι i v :=
  characterDual (F := Completion v) (show LocalCharacters ι i v →*
    (AlgebraicClosure (Completion v))ˣ from LevelPoints.extendEquiv ι i v x)

theorem toDual_ofChar (x : LevelPoints ι i (AlgebraicClosure F)) (φ : M ι i) :
    toDual ι i v x (ofChar ι i v φ) = Additive.ofMul ((LevelPoints.extendEquiv ι i v x).eval φ) :=
  rfl

variable {ι i v}

theorem toDual_ext {f g : dual ι i v}
    (h : ∀ φ : M ι i, f (ofChar ι i v φ) = g (ofChar ι i v φ)) : f = g :=
  LinearMap.ext fun m => by
    obtain ⟨φ, rfl⟩ := ofChar_surjective ι i v m
    exact h φ

theorem toDual_mul (x y : LevelPoints ι i (AlgebraicClosure F)) :
    toDual ι i v (x * y) = toDual ι i v x + toDual ι i v y := by
  refine toDual_ext fun φ => ?_
  change Additive.ofMul ((LevelPoints.extendEquiv ι i v (x * y)).eval φ) =
    Additive.ofMul ((LevelPoints.extendEquiv ι i v x).eval φ) +
      Additive.ofMul ((LevelPoints.extendEquiv ι i v y).eval φ)
  rw [map_mul, LevelPoints.mul_eval]
  rfl

theorem toDual_one : toDual ι i v 1 = 0 := by
  have h := toDual_mul (ι := ι) (i := i) (v := v) 1 1
  rw [mul_one] at h
  exact left_eq_add.mp h

theorem toDual_inv (x : LevelPoints ι i (AlgebraicClosure F)) :
    toDual ι i v x⁻¹ = -toDual ι i v x := by
  have h := toDual_mul (ι := ι) (i := i) (v := v) x⁻¹ x
  rw [inv_mul_cancel, toDual_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem toDual_injective : Function.Injective (toDual ι i v) := by
  intro x y h
  apply (LevelPoints.extendEquiv ι i v).injective
  ext φ : 1
  exact congrArg (fun f : dual ι i v => Additive.toMul (f (ofChar ι i v φ))) h

theorem extendEquiv_smul_eval (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : LevelPoints ι i (AlgebraicClosure F)) (φ : M ι i) :
    (LevelPoints.extendEquiv ι i v (decomp ι v σ • x)).eval φ =
      Units.map (σ : AlgebraicClosure (Completion v) →* AlgebraicClosure (Completion v))
        ((LevelPoints.extendEquiv ι i v x).eval ((decomp ι v σ)⁻¹ • φ)) :=
  Units.ext (decompositionHom_apply (embedding ι v) σ
    ((x.eval ((decomp ι v σ)⁻¹ • φ)) : AlgebraicClosure F))

theorem toDual_smul (σ : Gal(AlgebraicClosure (Completion v)/Completion v))
    (x : LevelPoints ι i (AlgebraicClosure F)) :
    toDual ι i v (decomp ι v σ • x) = (dual ι i v).ρ σ (toDual ι i v x) := by
  refine toDual_ext fun φ => ?_
  change Additive.ofMul ((LevelPoints.extendEquiv ι i v (decomp ι v σ • x)).eval φ) =
    (unitsModule (Completion v) (AlgebraicClosure (Completion v))).ρ σ
      (Additive.ofMul ((LevelPoints.extendEquiv ι i v x).eval (decomp ι v σ⁻¹ • φ)))
  rw [extendEquiv_smul_eval, map_inv]
  rfl

theorem dualMap_inflHom_toDual {j : Index F} (h : i ≤ j)
    (x : LevelPoints ι j (AlgebraicClosure F)) :
    (dualMap (unitsModule (Completion v) (AlgebraicClosure (Completion v)))
      (inflHom (v := v) h)).hom (toDual ι j v x) = toDual ι i v (LevelPoints.transition ι _ h x) := by
  refine toDual_ext fun φ => ?_
  change Additive.ofMul ((LevelPoints.extendEquiv ι j v x).eval (inflate ι h φ)) =
    Additive.ofMul ((LevelPoints.extendEquiv ι i v (LevelPoints.transition ι _ h x)).eval φ)
  rw [LevelPoints.extendEquiv_transition, LevelPoints.transition_eval]

end LocalCharacters

open LocalCharacters

variable {ι}

section Classes

variable {v : Place F} (c : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F))

/-- The crossed homomorphism into the Cartier dual of the local character module given by a
crossed homomorphism into the global rigid band. -/
def levelCocycle (i : Index F) (σ : Gal(AlgebraicClosure (Completion v)/Completion v)) :
    dual ι i v :=
  toDual ι i v (proj ι i _ (c σ))

variable {c}

theorem isLocallyConstant_levelCocycle (hc : Continuous c) (i : Index F) :
    IsLocallyConstant (levelCocycle c i) := by
  have : IsLocallyConstant fun σ => proj ι i (AlgebraicClosure F) (c σ) :=
    (IsLocallyConstant.iff_continuous _).mpr ((proj ι i _).continuous.comp hc)
  exact this.comp _

theorem levelCocycle_mul (hcoc : ∀ σ τ, c (σ * τ) = c σ * decomp ι v σ • c τ) (i : Index F)
    (σ τ : Gal(AlgebraicClosure (Completion v)/Completion v)) :
    levelCocycle c i (σ * τ) = levelCocycle c i σ + (dual ι i v).ρ σ (levelCocycle c i τ) := by
  rw [levelCocycle, hcoc, map_mul, proj_smul, LocalCharacters.toDual_mul,
    LocalCharacters.toDual_smul]
  rfl

theorem exists_levelCocycle (hc : Continuous c)
    (hcoc : ∀ σ τ, c (σ * τ) = c σ * decomp ι v σ • c τ) (i : Index F) :
    ∃ z : cocycles (dual ι i v) 1, ∀ σ,
      cochainOf _ (cocycleι _ 1 z) (fun _ => σ) = levelCocycle c i σ :=
  exists_cocycles_one_of_crossedHom (dual ι i v) (levelCocycle c i)
    (isLocallyConstant_levelCocycle hc i) (levelCocycle_mul hcoc i)

end Classes

/-- The class at level `i` vanishes once its cup product with every class of the local
character module vanishes; this is checked by inflating to a level where that class dies. -/
theorem levelClass_eq_zero {v : Place F}
    {c : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F)}
    (z : ∀ i, cocycles (dual ι i v) 1)
    (hz : ∀ i σ, cochainOf _ (cocycleι _ 1 (z i)) (fun _ => σ) = levelCocycle c i σ)
    (i : Index F)
    (hinj : (∀ x : cohomology (rep ι i v) 1,
      cupPairing (evalPairing (unitsModule (Completion v) (AlgebraicClosure (Completion v)))
        (rep ι i v)) (show 1 + 1 = 2 from rfl) x (cohomologyπ _ 1 (z i)) = 0) →
          cohomologyπ _ 1 (z i) = 0) :
    cohomologyπ _ 1 (z i) = 0 := by
  refine eq_zero_of_forall_coeffMap_eq_zero
    (unitsModule (Completion v) (AlgebraicClosure (Completion v))) (rep ι i v) _ hinj ?_
  intro x
  induction x using cohomology_induction_on with
  | h w =>
  let y : Gal(AlgebraicClosure (Completion v)/Completion v) → M ι i := fun σ =>
    Multiplicative.toAdd (Additive.toMul (cochainOf _ (cocycleι _ 1 w) (fun _ => σ)))
  have hyloc : IsLocallyConstant y :=
    ((isLocallyConstant_cochainOf _).comp_continuous (continuous_pi fun _ => continuous_id)).comp _
  have hycoc : ∀ σ τ, y (σ * τ) = y σ + decomp ι v σ • y τ := fun σ τ => by
    have := cocycle_mul_of_d_eq_zero (d_cocycleι w) σ τ
    simp only [y, this]
    exact add_comm _ _
  obtain ⟨j, h, m, hm⟩ := exists_inflate_eq_smul_sub_self i v y hyloc hycoc
  refine ⟨rep ι j v, inferInstance, inferInstance, inflHom h, cohomologyπ _ 1 (z j), ?_, ?_⟩
  · rw [cohomologyMap_cohomologyπ, cohomologyπ_one_eq_zero_iff]
    refine ⟨ofChar ι j v m, fun σ => ?_⟩
    change cochainOf _ (cocycleι _ 1 (HomologicalComplex.cyclesMap
      (coeffCochainsMap (inflHom h)) 1 w)) (fun _ => σ) = _
    rw [cochainOf_cocycleι_cyclesMap]
    change (inflHom h).hom (ofChar ι i v (y σ)) = _
    rw [inflHom_ofChar, hm σ]
    rfl
  · rw [cohomologyMap_cohomologyπ]
    congr 1
    apply cocycles_ext
    funext g
    rw [cochainOf_cocycleι_cyclesMap, fin_one_eq_const g]
    beta_reduce
    rw [hz, hz, levelCocycle, levelCocycle, dualMap_inflHom_toDual, proj_transition]

/-- At every finite level, the image of a continuous crossed homomorphism of `Γ_v` into the
global rigid band is a coboundary. -/
theorem exists_proj_eq_inv_mul_smul (v : Place F)
    (c : Gal(AlgebraicClosure (Completion v)/Completion v) → P ι (AlgebraicClosure F))
    (hc : Continuous c) (hcoc : ∀ σ τ, c (σ * τ) = c σ * decomp ι v σ • c τ) (i : Index F) :
    ∃ p : LevelPoints ι i (AlgebraicClosure F),
      ∀ σ, proj ι i _ (c σ) = p⁻¹ * decomp ι v σ • p := by
  have hc1 : c 1 = 1 := by
    have := hcoc 1 1
    rw [mul_one, map_one, one_smul] at this
    exact left_eq_mul.mp this
  choose z hz using exists_levelCocycle hc hcoc
  -- the vanishing of the class at level `i`
  have hzero : ∀ (hinj : (∀ x : cohomology (rep ι i v) 1,
      cupPairing (evalPairing (unitsModule (Completion v) (AlgebraicClosure (Completion v)))
        (rep ι i v)) (show 1 + 1 = 2 from rfl) x (cohomologyπ _ 1 (z i)) = 0) →
          cohomologyπ _ 1 (z i) = 0),
      ∃ p : LevelPoints ι i (AlgebraicClosure F),
        ∀ σ, proj ι i _ (c σ) = p⁻¹ * decomp ι v σ • p := by
    intro hinj
    have h0 := levelClass_eq_zero z hz i hinj
    obtain ⟨a, ha⟩ := (cohomologyπ_one_eq_zero_iff _ (z i)).mp h0
    let p : LevelPoints ι i (AlgebraicClosure F) := (LevelPoints.extendEquiv ι i v).symm
      (show LevelPoints ι i (AlgebraicClosure (Completion v)) from
        dualCharacter (A := LocalCharacters ι i v) a)
    have hp : toDual ι i v p = a := by
      refine toDual_ext fun φ => ?_
      rw [toDual_ofChar, MulEquiv.apply_symm_apply]
      rfl
    refine ⟨p, fun σ => toDual_injective (v := v) ?_⟩
    have := ha σ
    change cochainOf _ (cocycleι _ 1 (z i)) (fun _ => σ) = _ at this
    rw [hz] at this
    rw [LocalCharacters.toDual_mul, LocalCharacters.toDual_inv, LocalCharacters.toDual_smul, hp]
    change levelCocycle c i σ = _
    rw [this]
    abel
  rcases v with w | v
  · by_cases hw : w.IsReal
    · apply hzero
      intro hγ
      let _ : Fintype Gal(AlgebraicClosure w.Completion/w.Completion) := Fintype.ofFinite _
      have hb := ((@realLocalDuality F _ _ w _ hw (rep ι i (Sum.inl w) :)
        (isSmoothRep ι i (Sum.inl w)) (finite_rep ι i (Sum.inl w))).2.1).2
      apply hb.1
      refine (AddMonoidHom.ext fun x => ?_).trans (map_zero _).symm
      exact (congrArg (realInvariantQZ w) (hγ x)).trans (map_zero _)
    · have hc' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
      refine ⟨1, fun σ => ?_⟩
      have hσ : σ = 1 := eq_one_of_isComplex w hc' σ
      rw [hσ, hc1, map_one, smul_one, inv_one, mul_one]
  · apply hzero
    intro hγ
    have hst := PoitouTate.localTateDualityStatement.{u}
    unfold PoitouTate.LocalTateDualityStatement at hst
    have hb := (@hst F _ _ v (rep ι i (Sum.inr v) :) (isSmoothRep ι i (Sum.inr v))
      (finite_rep ι i (Sum.inr v)) 1 1 (show 1 + 1 = 2 from rfl)).2
    apply hb.1
    refine (AddMonoidHom.ext fun x => ?_).trans (map_zero _).symm
    exact (congrArg (finiteInvariant v) (hγ x)).trans (map_zero _)

end Langlands.Endoscopy.Rigid.Global
