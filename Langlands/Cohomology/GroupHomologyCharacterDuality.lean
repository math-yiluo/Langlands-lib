import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Characters of first group homology

For a representation `A` of a group `G` and an abelian group `D`, crossed homomorphisms of
`G` into the additive characters `A →+ D` (with the contragredient action) pair with first
group homology. When `D` is an injective abelian group this identifies their cohomology
classes with all characters of `H₁(G, A)`, compatibly with corestriction and restriction.
-/

noncomputable section

open CategoryTheory groupHomology Finsupp

universe u v

namespace Langlands.CharacterDuality

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (D : Type v) [AddCommGroup D]

/-- The contragredient action on characters: `(g • χ)(a) = χ (g⁻¹ • a)`. -/
def act (g : G) (χ : A →+ D) : A →+ D := χ.comp (A.ρ g⁻¹).toAddMonoidHom

@[simp] theorem act_apply (g : G) (χ : A →+ D) (a : A) : act A D g χ a = χ (A.ρ g⁻¹ a) := rfl

theorem act_add (g : G) (χ ψ : A →+ D) : act A D g (χ + ψ) = act A D g χ + act A D g ψ := rfl

/-- Crossed homomorphisms into characters: `z (g h) = z g + g • z h`. -/
def cocycles : AddSubgroup (G → A →+ D) where
  carrier := {z | ∀ g h, z (g * h) = z g + act A D g (z h)}
  add_mem' {z w} hz hw g h := by
    change z (g * h) + w (g * h) = (z g + w g) + act A D g (z h + w h)
    rw [hz g h, hw g h, act_add]
    abel
  zero_mem' g h := by
    ext a
    simp
  neg_mem' {z} hz g h := by
    ext a
    have := DFunLike.congr_fun (hz g h) a
    simp only [AddMonoidHom.add_apply, act_apply] at this
    simp only [Pi.neg_apply, AddMonoidHom.neg_apply, AddMonoidHom.add_apply, act_apply, this]
    abel

theorem mem_cocycles_iff (z : G → A →+ D) :
    z ∈ cocycles A D ↔ ∀ g h a, z (g * h) a = z g a + z h (A.ρ g⁻¹ a) := by
  constructor
  · intro hz g h a
    exact DFunLike.congr_fun (hz g h) a
  · intro hz g h
    ext a
    exact hz g h a

/-- The coboundary `g ↦ g • χ - χ` of a character. -/
def coboundary : (A →+ D) →+ (G → A →+ D) where
  toFun χ g := act A D g χ - χ
  map_zero' := by
    funext g
    ext a
    simp
  map_add' χ ψ := by
    funext g
    ext a
    simp only [act_apply, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, Pi.add_apply]
    abel

@[simp] theorem coboundary_apply (χ : A →+ D) (g : G) (a : A) :
    coboundary A D χ g a = χ (A.ρ g⁻¹ a) - χ a := rfl

theorem coboundary_mem (χ : A →+ D) : coboundary A D χ ∈ cocycles A D := by
  rw [mem_cocycles_iff]
  intro g h a
  simp only [coboundary_apply, mul_inv_rev, map_mul, Module.End.mul_apply]
  abel

/-- Coboundaries as a subgroup of the crossed homomorphisms. -/
def coboundaries : AddSubgroup (cocycles A D) :=
  (coboundary A D).range.comap (cocycles A D).subtype

/-- Classes of crossed homomorphisms into characters. -/
abbrev DualH1 := cocycles A D ⧸ coboundaries A D

/-- Evaluation of a chain on a family of characters. -/
def eval (z : G → A →+ D) : (G →₀ A) →+ D := Finsupp.liftAddHom z

@[simp] theorem eval_single (z : G → A →+ D) (g : G) (a : A) : eval A D z (single g a) = z g a := by
  simp [eval]

theorem eval_d₂₁ {z : G → A →+ D} (hz : z ∈ cocycles A D) (x : G × G →₀ A) :
    eval A D z ((d₂₁ A).hom x) = 0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | single g a =>
    rw [d₂₁_single, map_add, map_sub, eval_single, eval_single, eval_single,
      (mem_cocycles_iff A D z).1 hz g.1 g.2 a]
    abel

theorem eval_coboundary (χ : A →+ D) (c : G →₀ A) :
    eval A D (coboundary A D χ) c = χ ((d₁₀ A).hom c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single g a => rw [eval_single, coboundary_apply, d₁₀_single, map_sub]

/-- The projection from cycles to first homology, as an additive map. -/
def h1Proj : cycles₁ A →+ H1 A := (H1π A).hom.toAddMonoidHom

theorem h1Proj_apply (x : cycles₁ A) : h1Proj A x = H1π A x := rfl

theorem H1π_surjective : Function.Surjective (H1π A) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

theorem h1Proj_surjective : Function.Surjective (h1Proj A) := H1π_surjective A

theorem h1Proj_ker_le (f : cycles₁ A →+ D) (hf : ∀ x : cycles₁ A, x.1 ∈ boundaries₁ A → f x = 0) :
    (h1Proj A).ker ≤ f.ker := fun x hx => hf x ((H1π_eq_zero_iff x).1 hx)

/-- Lift an additive map on cycles vanishing on boundaries to first homology. -/
def liftH1 (f : cycles₁ A →+ D) (hf : ∀ x : cycles₁ A, x.1 ∈ boundaries₁ A → f x = 0) :
    H1 A →+ D :=
  (QuotientAddGroup.lift (h1Proj A).ker f (h1Proj_ker_le A D f hf)).comp
    (QuotientAddGroup.quotientKerEquivOfSurjective (h1Proj A) (h1Proj_surjective A)).symm.toAddMonoidHom

theorem liftH1_H1π (f : cycles₁ A →+ D) (hf : ∀ x : cycles₁ A, x.1 ∈ boundaries₁ A → f x = 0)
    (x : cycles₁ A) : liftH1 A D f hf (H1π A x) = f x := by
  have h : (QuotientAddGroup.quotientKerEquivOfSurjective (h1Proj A) (h1Proj_surjective A)).symm
      (h1Proj A x) = QuotientAddGroup.mk x := by
    rw [AddEquiv.symm_apply_eq]
    rfl
  rw [← h1Proj_apply]
  simp only [liftH1, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
  rw [h, QuotientAddGroup.lift_mk]

/-- The character of `H₁(G, A)` defined by a crossed homomorphism. -/
def cocycleChar (z : cocycles A D) : H1 A →+ D :=
  liftH1 A D ((eval A D z.1).comp (cycles₁ A).subtype.toAddMonoidHom) (fun x hx => by
    obtain ⟨y, hy⟩ := hx
    change eval A D z.1 x.1 = 0
    rw [← hy]
    exact eval_d₂₁ A D z.2 y)

theorem cocycleChar_H1π (z : cocycles A D) (x : cycles₁ A) :
    cocycleChar A D z (H1π A x) = eval A D z.1 x.1 :=
  liftH1_H1π A D _ _ x

theorem cocycleChar_add (z w : cocycles A D) :
    cocycleChar A D (z + w) = cocycleChar A D z + cocycleChar A D w := by
  ext y
  obtain ⟨x, rfl⟩ := H1π_surjective A y
  rw [AddMonoidHom.add_apply, cocycleChar_H1π, cocycleChar_H1π, cocycleChar_H1π]
  change eval A D (z.1 + w.1) x.1 = eval A D z.1 x.1 + eval A D w.1 x.1
  simp [eval]

/-- The pairing of crossed homomorphisms with first homology, on cocycles. -/
def cocycleCharHom : cocycles A D →+ (H1 A →+ D) where
  toFun := cocycleChar A D
  map_zero' := by
    ext y
    obtain ⟨x, rfl⟩ := H1π_surjective A y
    rw [cocycleChar_H1π]
    simp [eval]
  map_add' := cocycleChar_add A D

theorem coboundaries_le_ker : coboundaries A D ≤ (cocycleCharHom A D).ker := by
  rintro z ⟨χ, hχ⟩
  rw [AddMonoidHom.mem_ker]
  ext y
  obtain ⟨x, rfl⟩ := H1π_surjective A y
  change cocycleChar A D z (H1π A x) = 0
  rw [cocycleChar_H1π]
  have hz : z.1 = coboundary A D χ := hχ.symm
  rw [hz, eval_coboundary]
  have hx : (d₁₀ A).hom x.1 = 0 := x.2
  rw [hx, map_zero]

/-- The pairing of classes of crossed homomorphisms with first homology. -/
def toChar : DualH1 A D →+ (H1 A →+ D) :=
  QuotientAddGroup.lift _ (cocycleCharHom A D) (coboundaries_le_ker A D)

@[simp] theorem toChar_mk (z : cocycles A D) :
    toChar A D (QuotientAddGroup.mk z) = cocycleChar A D z := rfl

theorem mk_eq_zero_iff (z : cocycles A D) :
    (QuotientAddGroup.mk z : DualH1 A D) = 0 ↔ ∃ χ, z.1 = coboundary A D χ := by
  rw [QuotientAddGroup.eq_zero_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    exact ⟨χ, hχ.symm⟩
  · rintro ⟨χ, hχ⟩
    exact ⟨χ, hχ.symm⟩


theorem toChar_injective (hD : Module.Baer ℤ D) : Function.Injective (toChar A D) := by
  rw [← AddMonoidHom.ker_eq_bot_iff, eq_bot_iff]
  intro c hc
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  rw [AddMonoidHom.mem_ker, toChar_mk] at hc
  -- `eval z` vanishes on the cycles, i.e. on the kernel of `d₁₀`.
  have hcyc : ∀ c : G →₀ A, (d₁₀ A).hom c = 0 → eval A D z.1 c = 0 := by
    intro c hc0
    have h := DFunLike.congr_fun hc (H1π A ⟨c, hc0⟩)
    rwa [cocycleChar_H1π] at h
  let d : (G →₀ A) →+ A := (d₁₀ A).hom.toAddMonoidHom
  have hker : d.ker ≤ (eval A D z.1).ker := fun c hc0 => hcyc c hc0
  -- Factor `eval z` through the range of `d₁₀` and extend to `A`.
  let g : d.range →+ D := (QuotientAddGroup.lift d.ker (eval A D z.1) hker).comp
    (QuotientAddGroup.quotientKerEquivRange d).symm.toAddMonoidHom
  have hg : ∀ c, g ⟨d c, c, rfl⟩ = eval A D z.1 c := by
    intro c
    have h : (QuotientAddGroup.quotientKerEquivRange d).symm ⟨d c, c, rfl⟩ =
        QuotientAddGroup.mk c := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    simp only [g, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [h, QuotientAddGroup.lift_mk]
  obtain ⟨χ, hχ⟩ := Module.Baer.extension_property_addMonoidHom hD d.range.subtype
    Subtype.coe_injective g
  rw [AddSubgroup.mem_bot, QuotientAddGroup.eq_zero_iff]
  refine ⟨χ, ?_⟩
  funext g'
  ext a
  change coboundary A D χ g' a = z.1 g' a
  rw [coboundary_apply, ← map_sub, ← d₁₀_single]
  have h1 := DFunLike.congr_fun hχ ⟨d (single g' a), single g' a, rfl⟩
  simp only [AddMonoidHom.comp_apply] at h1
  change χ (d (single g' a)) = _
  rw [show χ (d (single g' a)) = χ (d.range.subtype ⟨d (single g' a), single g' a, rfl⟩) from rfl,
    h1, hg, eval_single]

theorem toChar_surjective (hD : Module.Baer ℤ D) : Function.Surjective (toChar A D) := by
  intro φ
  let f₀ : cycles₁ A →+ D := φ.comp (h1Proj A)
  obtain ⟨f, hf⟩ := Module.Baer.extension_property_addMonoidHom hD
    (cycles₁ A).subtype.toAddMonoidHom Subtype.coe_injective f₀
  have hf' : ∀ x : cycles₁ A, f x.1 = φ (H1π A x) := fun x => DFunLike.congr_fun hf x
  let z : G → A →+ D := fun g => f.comp (Finsupp.singleAddHom g)
  have hfb : ∀ y : G × G →₀ A, f ((d₂₁ A).hom y) = 0 := by
    intro y
    have hy : (d₂₁ A).hom y ∈ cycles₁ A :=
      mem_cycles₁_of_mem_boundaries₁ _ ⟨y, rfl⟩
    rw [hf' ⟨_, hy⟩, (H1π_eq_zero_iff _).2 ⟨y, rfl⟩, map_zero]
  have hz : z ∈ cocycles A D := by
    rw [mem_cocycles_iff]
    intro g h a
    have h0 := hfb (single (g, h) a)
    rw [d₂₁_single, map_add, map_sub] at h0
    change f (single (g * h) a) = f (single g a) + f (single h (A.ρ g⁻¹ a))
    rw [← sub_eq_zero, ← neg_eq_zero, ← h0]
    abel
  have hev : eval A D z = f := by
    apply Finsupp.addHom_ext
    intro g a
    rw [eval_single]
    rfl
  refine ⟨QuotientAddGroup.mk ⟨z, hz⟩, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := H1π_surjective A y
  rw [toChar_mk, cocycleChar_H1π]
  change eval A D z x.1 = _
  rw [hev, hf']

theorem toChar_bijective (hD : Module.Baer ℤ D) : Function.Bijective (toChar A D) :=
  ⟨toChar_injective A D hD, toChar_surjective A D hD⟩

section Pull

variable {A} {H : Type u} [Group H] {B : Rep.{u} k H} (f : G →* H) (φ : A ⟶ Rep.res f B)

theorem hom_comm_res (g : G) (a : A) : φ.hom (A.ρ g⁻¹ a) = B.ρ (f g)⁻¹ (φ.hom a) := by
  rw [Rep.hom_comm_apply φ g⁻¹ a, ← map_inv f g]
  rfl

/-- Pull back a crossed homomorphism along a group homomorphism and an equivariant map. -/
def pullCocycles : cocycles B D →+ cocycles A D where
  toFun z := ⟨fun g => (z.1 (f g)).comp φ.hom.toLinearMap.toAddMonoidHom, by
    rw [mem_cocycles_iff]
    intro g h a
    have h1 := (mem_cocycles_iff B D z.1).1 z.2 (f g) (f h) (φ.hom a)
    change z.1 (f (g * h)) (φ.hom a) = z.1 (f g) (φ.hom a) + z.1 (f h) (φ.hom (A.ρ g⁻¹ a))
    rw [hom_comm_res f φ g a, map_mul, h1]⟩
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem pullCocycles_apply (z : cocycles B D) (g : G) (a : A) :
    (pullCocycles D f φ z).1 g a = z.1 (f g) (φ.hom a) := rfl

theorem pullCocycles_coboundaries :
    coboundaries B D ≤ (coboundaries A D).comap (pullCocycles D f φ) := by
  rintro z ⟨χ, hχ⟩
  refine ⟨χ.comp φ.hom.toLinearMap.toAddMonoidHom, ?_⟩
  funext g
  ext a
  have hz : z.1 = coboundary B D χ := hχ.symm
  change χ (φ.hom (A.ρ g⁻¹ a)) - χ (φ.hom a) = z.1 (f g) (φ.hom a)
  rw [hz, coboundary_apply, hom_comm_res f φ g a]

/-- Pull back classes. -/
def pullH1 : DualH1 B D →+ DualH1 A D :=
  QuotientAddGroup.map _ _ (pullCocycles D f φ) (pullCocycles_coboundaries D f φ)

@[simp] theorem pullH1_mk (z : cocycles B D) :
    pullH1 D f φ (QuotientAddGroup.mk z) = QuotientAddGroup.mk (pullCocycles D f φ z) := rfl

theorem eval_chainsMap₁ (z : cocycles B D) (c : G →₀ A) :
    eval B D z.1 ((chainsMap₁ f φ).hom c) = eval A D (pullCocycles D f φ z).1 c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single g a =>
    rw [eval_single]
    simp [chainsMap₁, eval_single]

/-- The induced map on first homology and the pullback of classes are adjoint. -/
theorem toChar_map (c : DualH1 B D) (y : H1 A) :
    toChar B D c (groupHomology.map f φ 1 y) = toChar A D (pullH1 D f φ c) y := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨x, rfl⟩ := H1π_surjective A y
  rw [pullH1_mk, toChar_mk, toChar_mk, cocycleChar_H1π]
  have h : groupHomology.map f φ 1 (H1π A x) = H1π B (mapCycles₁ f φ x) := by
    have := congrArg (fun ψ : ModuleCat.of k (cycles₁ A) ⟶ H1 B => ψ x) (H1π_comp_map f φ)
    simpa only [ConcreteCategory.comp_apply] using this
  rw [h, cocycleChar_H1π, coe_mapCycles₁]
  exact eval_chainsMap₁ D f φ z x.1

end Pull

section Subgroup

variable (H : Subgroup G)

/-- Restriction of classes to a subgroup. -/
abbrev resH1 : DualH1 A D →+ DualH1 (Rep.res H.subtype A) D :=
  pullH1 D H.subtype (𝟙 (Rep.res H.subtype A))

theorem resH1_mk_eq_zero_iff (z : cocycles A D) :
    resH1 A D H (QuotientAddGroup.mk z) = 0 ↔
      ∃ χ : A →+ D, ∀ h : H, ∀ a : A, z.1 h a = χ (A.ρ (h : G)⁻¹ a) - χ a := by
  rw [resH1, pullH1_mk, mk_eq_zero_iff]
  constructor
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, fun h a => ?_⟩
    exact DFunLike.congr_fun (congrFun hχ h) a
  · rintro ⟨χ, hχ⟩
    refine ⟨χ, ?_⟩
    funext h
    ext a
    exact hχ h a

/-- Corestriction on first homology. -/
abbrev coresH1 : H1 (Rep.res H.subtype A) ⟶ H1 A :=
  groupHomology.map H.subtype (𝟙 (Rep.res H.subtype A)) 1

/-- Corestriction and restriction are adjoint for the pairing. -/
theorem toChar_cores (c : DualH1 A D) (y : H1 (Rep.res H.subtype A)) :
    toChar A D c (coresH1 A H y) = toChar (Rep.res H.subtype A) D (resH1 A D H c) y :=
  toChar_map D H.subtype (𝟙 (Rep.res H.subtype A)) c y

end Subgroup

section Family

variable {ι : Type*} (H : ι → Subgroup G)

/-- The subgroup of `H₁(G, A)` generated by the corestrictions from the `H i`. -/
def coresRange : AddSubgroup (H1 A) :=
  ⨆ i, (coresH1 A (H i)).hom.toAddMonoidHom.range

/-- Classes trivial on every `H i`. -/
def sha : AddSubgroup (DualH1 A D) :=
  ⨅ i, (resH1 A D (H i)).ker

theorem mem_sha_iff (hD : Module.Baer ℤ D) (c : DualH1 A D) :
    c ∈ sha A D H ↔ coresRange A H ≤ (toChar A D c).ker := by
  rw [sha, AddSubgroup.mem_iInf, coresRange, iSup_le_iff]
  refine forall_congr' fun i => ?_
  rw [AddMonoidHom.mem_ker]
  constructor
  · rintro hc _ ⟨y, rfl⟩
    rw [AddMonoidHom.mem_ker]
    change toChar A D c (coresH1 A (H i) y) = 0
    rw [toChar_cores, hc, map_zero, AddMonoidHom.zero_apply]
  · intro hle
    apply toChar_injective (Rep.res (H i).subtype A) D hD
    rw [map_zero]
    ext y
    rw [← toChar_cores]
    exact hle ⟨y, rfl⟩

/-- The characters of `H₁(G, A)` modulo corestrictions defined by classes trivial on every
`H i`. -/
def shaChar (hD : Module.Baer ℤ D) : sha A D H →+ (H1 A ⧸ coresRange A H →+ D) where
  toFun c := QuotientAddGroup.lift _ (toChar A D c.1) ((mem_sha_iff A D H hD c.1).1 c.2)
  map_zero' := by
    ext y
    simp
  map_add' c c' := by
    ext y
    simp

theorem shaChar_apply_mk (hD : Module.Baer ℤ D) (c : sha A D H) (y : H1 A) :
    shaChar A D H hD c (QuotientAddGroup.mk y) = toChar A D c.1 y := rfl

theorem shaChar_bijective (hD : Module.Baer ℤ D) : Function.Bijective (shaChar A D H hD) := by
  constructor
  · intro c c' h
    apply Subtype.ext
    apply toChar_injective A D hD
    ext y
    exact DFunLike.congr_fun h (QuotientAddGroup.mk y)
  · intro ψ
    obtain ⟨c, hc⟩ := toChar_surjective A D hD (ψ.comp (QuotientAddGroup.mk' _))
    have hmem : c ∈ sha A D H := by
      rw [mem_sha_iff A D H hD, hc]
      intro y hy
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        (QuotientAddGroup.eq_zero_iff y).2 hy, map_zero]
    refine ⟨⟨c, hmem⟩, ?_⟩
    ext y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      shaChar_apply_mk, hc, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply]

end Family

/-- Every complex number has roots of every positive order, so `ℂˣ` is divisible. -/
noncomputable instance : RootableBy ℂˣ ℕ :=
  rootableByOfPowLeftSurj _ _ fun {n} hn y => by
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) (Nat.pos_of_ne_zero hn)
    have hne : a ≠ 0 := by
      rintro rfl
      exact y.ne_zero (by rw [← ha, zero_pow hn])
    exact ⟨Units.mk0 a hne, Units.ext (by simp [ha])⟩

/-- The additive group of `ℂˣ` is divisible. -/
noncomputable instance : DivisibleBy (Additive ℂˣ) ℤ :=
  divisibleByOfSMulRightSurj _ _ fun {n} hn y => by
    let : RootableBy ℂˣ ℤ := Group.rootableByIntOfRootableByNat ℂˣ
    obtain ⟨a, ha⟩ := RootableBy.surjective_pow (A := ℂˣ) (α := ℤ) hn y.toMul
    refine ⟨Additive.ofMul a, ?_⟩
    change n • Additive.ofMul a = y
    rw [← ofMul_zpow]
    exact congrArg Additive.ofMul ha

end Langlands.CharacterDuality
