import Langlands.Endoscopy.Rigid.Global.GlobalSection
import Langlands.Endoscopy.Rigid.Global.Localization

/-! # Inflation and restriction in global rigid cohomology

The first three terms after the initial point of (3.18) and the left
localization square of §3.6 in Kaletha, *Global rigid inner forms*.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open Galois TwistedConjugacy StableOrbit

universe u w w'

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  (E : PExtension ι) {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  {Z : Subgroup G}

local notation "Γ" => Gal(AlgebraicClosure F/F)

instance : One (InvariantHom ι Z) :=
  ⟨⟨1, IsLocallyConstant.const 1, fun _ => Z.one_mem, fun _ _ => (smul_one _).symm⟩⟩

theorem inflation_injective : Function.Injective (inflation (Z := Z) E) := by
  intro x y he
  obtain ⟨c, hc, hx⟩ := x.property
  obtain ⟨d, hd, hy⟩ := y.property
  rw [inflation_eq E x c hc hx, inflation_eq E y d hd hy] at he
  obtain ⟨a, ha⟩ := Quotient.exact he
  apply Subtype.ext
  rw [← hx, ← hy]
  refine Quotient.sound ⟨a, fun σ => ?_⟩
  obtain ⟨e, rfl⟩ := E.surjective_proj σ
  exact ha e

variable {E} in
/-- A cocycle trivial on the band factors through the Galois projection. -/
theorem GlobalSection.descend (s : GlobalSection E) (z : RigidCocycle E G Z)
    (hz : restrictCocycle E z = 1) : ∀ x, z.val.val (s.s (E.proj x)) = z.val.val x := by
  intro x
  have ht : z.val.val (E.incl (s.coord x)) = 1 := DFunLike.congr_fun hz _
  have h := congrArg z.val.val (s.decompose x)
  rw [z.val.property, E.smul_def, E.proj_incl, one_smul, ht, one_mul] at h
  exact h

variable {E} in
/-- Descent of a rigid cocycle trivial on the band to an ordinary cocycle. -/
def GlobalSection.descended (s : GlobalSection E) (z : RigidCocycle E G Z)
    (hz : restrictCocycle E z = 1) : Cocycle Γ G :=
  ⟨z.val.val ∘ s.s, fun σ τ => by
    have h := s.descend z hz (s.s σ * s.s τ)
    rw [map_mul, s.proj, s.proj, z.val.property, E.smul_def, s.proj] at h
    exact h⟩

theorem restriction_inflation (hZ : Z ≤ Subgroup.center G) (x : LocallyConstantH1 Γ G) :
    restriction E hZ (inflation E x) = 1 := by
  obtain ⟨c, hc, hx⟩ := x.property
  rw [inflation_eq E x c hc hx]
  apply Subtype.ext
  ext p
  change c.val (E.proj (E.incl p)) = 1
  rw [E.proj_incl, cocycle_one]

theorem mem_range_inflation_iff (hZ : Z ≤ Subgroup.center G) (x : RigidH1 E G Z) :
    x ∈ Set.range (inflation E) ↔ restriction E hZ x = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact restriction_inflation E hZ y
  induction x using Quotient.inductionOn with
  | _ z =>
    intro h
    have hz : restrictCocycle E z = 1 := congrArg Subtype.val h
    let s := GlobalSection.ofExtension E
    let c := s.descended z hz
    have hc : IsLocallyConstant c.val := z.property.1.comp_continuous s.continuous
    let y : LocallyConstantH1 Γ G := ⟨Quotient.mk _ c, c, hc, rfl⟩
    refine ⟨y, ?_⟩
    rw [inflation_eq E y c hc rfl]
    exact congrArg (RigidH1.mk E) (Subtype.ext (Subtype.ext (funext (s.descend z hz))))

/-- Ordinary Galois cohomology identifies with the fiber over the trivial
restriction. -/
def inflationEquiv (hZ : Z ≤ Subgroup.center G) :
    LocallyConstantH1 Γ G ≃ {x : RigidH1 E G Z // restriction E hZ x = 1} :=
  Equiv.ofBijective (fun x => ⟨inflation E x, restriction_inflation E hZ x⟩)
    ⟨fun _ _ h => inflation_injective E (Z := Z) (congrArg Subtype.val h), by
      rintro ⟨x, hx⟩
      obtain ⟨y, hy⟩ := (mem_range_inflation_iff E hZ x).mpr hx
      exact ⟨y, Subtype.ext hy⟩⟩

/-- With trivial band condition every rigid class is inflated. -/
def trivialSubgroupEquiv : LocallyConstantH1 Γ G ≃ RigidH1 E G ⊥ :=
  Equiv.ofBijective (inflation E) ⟨inflation_injective E, fun x => by
    apply (mem_range_inflation_iff E bot_le x).mpr
    apply Subtype.ext
    ext p
    exact (restriction E (Z := ⊥) bot_le x).property.2.1 p⟩

variable {E} {v : Place F} {W : UExtension (Completion v) (AlgebraicClosure (Completion v))}
  {H : Type w'} [Group H] [MulDistribMulAction Gal(AlgebraicClosure (Completion v)/Completion v) H]
  {D : Subgroup H} (L : LocalizingMap v E W) (f : CoefficientMap ι v Z D)

local notation "Γv" => Gal(AlgebraicClosure (Completion v)/Completion v)

/-- Ordinary restriction along a decomposition map followed by extension of coefficients. -/
def CoefficientMap.galoisCocycle (c : Cocycle Γ G) : Cocycle Γv H :=
  ⟨fun σ => f.map (c.val (decomp ι v σ)), fun σ τ => by
    change f.map (c.val (decomp ι v (σ * τ))) =
      f.map (c.val (decomp ι v σ)) * σ • f.map (c.val (decomp ι v τ))
    rw [map_mul, c.property, map_mul, f.map_smul]⟩

/-- Localization on ordinary continuous Galois cohomology. -/
def CoefficientMap.galoisLocalization (x : LocallyConstantH1 Γ G) : LocallyConstantH1 Γv H :=
  let c := f.galoisCocycle (Classical.choose x.property)
  ⟨Quotient.mk _ c, c, ((Classical.choose_spec x.property).1.comp_continuous
    (decomp ι v).continuous).comp f.map, rfl⟩

theorem CoefficientMap.galoisLocalization_eq (x : LocallyConstantH1 Γ G) (c : Cocycle Γ G)
    (hc : Quotient.mk (cohomologySetoid _ _) c = x.val) :
    (f.galoisLocalization x).val = Quotient.mk _ (f.galoisCocycle c) := by
  obtain ⟨a, ha⟩ := Quotient.exact ((Classical.choose_spec x.property).2.trans hc.symm)
  refine Quotient.sound ⟨f.map a, fun σ => ?_⟩
  change f.map (c.val (decomp ι v σ)) =
    (f.map a)⁻¹ * f.map ((Classical.choose x.property).val (decomp ι v σ)) * σ • f.map a
  rw [ha, map_mul, map_mul, map_inv, f.map_smul]

theorem localization_inflation (x : LocallyConstantH1 Γ G) :
    localization L f (inflation E x) = Rigid.inflation W (f.galoisLocalization x) := by
  let y := f.galoisLocalization x
  let c := Classical.choose x.property
  have h : Quotient.mk (cohomologySetoid _ _) (f.galoisCocycle c) =
      Quotient.mk _ (Classical.choose y.property) := (Classical.choose_spec y.property).2.symm
  obtain ⟨a, ha⟩ := Quotient.exact h
  refine Quotient.sound ⟨a, fun w => ?_⟩
  change (Classical.choose y.property).val (W.proj w) =
    a⁻¹ * f.map (c.val (E.proj (L.map w))) * W.proj w • a
  rw [L.proj_map]
  exact ha (W.proj w)

end Langlands.Endoscopy.Rigid.Global
