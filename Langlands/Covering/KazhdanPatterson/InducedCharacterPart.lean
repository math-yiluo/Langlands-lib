import Langlands.Covering.KazhdanPatterson.LocallyCharacterInduction
import Langlands.Representation.Exponents.SplitComponentWeights
import Langlands.Representation.Induction.CentralEvaluation
import Langlands.Representation.Induction.CompactQuotientProof

/-! # Character parts of induction with compact coset space -/

namespace Langlands.Induction

open KazhdanPatterson (characterPart mem_characterPart)

universe uG uA uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type uA} [Group A] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (P : Subgroup G) (σ : Representation ℂ P V)
  (ι : A →* P) (hι : ∀ a : A, ∀ g : G, (ι a : G) * g = g * ι a)
  (χ : A →* ℂˣ)

include hι in
/-- A fixed power gives a generalized character on the induced function
precisely when that power works at every evaluation. -/
theorem mem_smoothInduced_characterSpace_iff (d : ℕ) (f : SmoothFunctions P σ) :
    f ∈ characterSpace ((smoothInduced P σ).comp (P.subtype.comp ι)) χ d ↔
      ∀ x : G, eval P σ f x ∈ characterSpace (σ.comp ι) χ d := by
  refine ⟨fun h x => eval_mem_characterSpace P σ ι hι χ d h x, ?_⟩
  intro h
  apply (mem_characterSpace ((smoothInduced P σ).comp (P.subtype.comp ι)) χ d f).mpr
  intro a
  apply Subtype.ext
  apply Subtype.ext
  funext x
  let e := (centralEvaluation P σ ι hι x).toLinearMap
  let M := (σ.comp ι) a - (χ a : ℂ) • 1
  let N := ((smoothInduced P σ).comp (P.subtype.comp ι)) a - (χ a : ℂ) • 1
  have hcomm : M.comp e = e.comp N := by
    change ((σ.comp ι) a - (χ a : ℂ) • 1).comp e =
      e.comp (((smoothInduced P σ).comp (P.subtype.comp ι)) a - (χ a : ℂ) • 1)
    rw [LinearMap.sub_comp, LinearMap.comp_sub, (centralEvaluation P σ ι hι x).isIntertwining' a]
    congr 1
  have hpow := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm d) f
  change (M ^ d) (eval P σ f x) = eval P σ ((N ^ d) f) x at hpow
  change eval P σ ((N ^ d) f) x = 0
  exact hpow.symm.trans ((mem_characterSpace (σ.comp ι) χ d _).mp (h x) a)

private theorem mem_characterPart_iff_uniform
    {Q : Type*} [Group Q] {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ Q W) (s : A →* Q) (v : W) :
    v ∈ characterPart ρ s χ ↔ ∃ d : ℕ, v ∈ characterSpace (ρ.comp s) χ d := by
  simp only [mem_characterPart, mem_characterSpace, MonoidHom.comp_apply,
    Algebra.algebraMap_eq_smul_one]

/-- The action of an inducing element commutes with the central character tests. -/
def centralCoefficientAction (p : P) :
    Representation.IntertwiningMap (σ.comp ι) (σ.comp ι) where
  toLinearMap := σ p
  isIntertwining' a := by
    change σ p * σ (ι a) = σ (ι a) * σ p
    rw [← map_mul, ← map_mul]
    exact congrArg σ (Subtype.ext (hι a p).symm)

include hι in
/-- For compact `P \ G`, the generalized character part consists of the
smooth induced functions valued in the generalized character part of the
coefficient representation. A finite set of double cosets gives a common power. -/
theorem mem_smoothInduced_characterPart_iff [CompactSpace (LeftQuotient P)]
    (f : SmoothFunctions P σ) :
    f ∈ characterPart (smoothInduced P σ) (P.subtype.comp ι) χ ↔
      ∀ x : G, eval P σ f x ∈ characterPart σ ι χ := by
  classical
  rw [mem_characterPart_iff_uniform]
  constructor
  · rintro ⟨d, hd⟩ x
    exact (mem_characterPart_iff_uniform χ σ ι _).mpr
      ⟨d, eval_mem_characterSpace P σ ι hι χ d hd x⟩
  · intro h
    obtain ⟨K, hK⟩ := f.property
    obtain ⟨t, ht⟩ := exists_finset_doubleCoset_cover P K
    choose d hd using fun i : t => (mem_characterPart_iff_uniform χ σ ι _).mp (h i)
    let b := t.attach.sup d
    refine ⟨b, (mem_smoothInduced_characterSpace_iff P σ ι hι χ b f).mpr ?_⟩
    intro x
    obtain ⟨i, hi, p, hp, k, hk', rfl⟩ := ht x
    let i₀ : t := ⟨i, hi⟩
    have hle : d i₀ ≤ b := Finset.le_sup (f := d) (Finset.mem_attach t i₀)
    have ht₀ := characterSpace_mono (σ.comp ι) χ hle (hd i₀)
    have hk : eval P σ f (p * i * k) = eval P σ f (p * i) :=
      congrArg (fun g : EquivariantFunctions P σ => g.1 (p * i)) (hK ⟨k, hk'⟩)
    rw [hk, show eval P σ f (p * i) = σ ⟨p, hp⟩ (eval P σ f i) from f.1.property ⟨p, hp⟩ i]
    exact map_mem_characterSpace_of_intertwiningMap
      (centralCoefficientAction P σ ι hι ⟨p, hp⟩) χ b ht₀

end Langlands.Induction
