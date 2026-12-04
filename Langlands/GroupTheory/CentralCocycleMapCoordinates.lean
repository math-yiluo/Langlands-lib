import Langlands.GroupTheory.CentralCocycle
import Langlands.GroupTheory.CocycleMap

/-! # Coordinates of homomorphisms between central cocycle extensions -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl sectionMap)

attribute [local instance] trivialCoefficientAction

universe uG uH uA

variable {G : Type uG} {H : Type uH} {A : Type uA} [Group G] [Group H] [CommGroup A]
  (σ : CentralTwoCocycle G A) (τ : CentralTwoCocycle H A) (p : G →* H)

/-- Read the comparison cochain of a homomorphism in the chosen coordinates of
the two central cocycle extensions. -/
def mapDataOfHom (f : σ.Extension →* τ.Extension)
    (hf : ∀ a, f (inl σ a) = inl τ a) (hp : ∀ x, (f x).right = p x.right) :
    NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) p where
  cochain x := (f (sectionMap σ x)).left
  equivariant _ _ := rfl
  compatible x y := by
    have h := congrArg NormalizedTwoCocycle.Extension.left
      (congrArg f (NormalizedTwoCocycle.Extension.sectionMap_mul σ x y))
    rw [map_mul, map_mul, hf] at h
    change (f (sectionMap σ x)).left * (f (sectionMap σ y)).left *
        τ ((f (sectionMap σ x)).right, (f (sectionMap σ y)).right) =
      σ (x, y) * (f (sectionMap σ (x * y))).left *
        τ (1, (f (sectionMap σ (x * y))).right) at h
    simp only [hp, NormalizedTwoCocycle.Extension.sectionMap_right,
      NormalizedTwoCocycle.one_left, mul_one] at h
    exact h.symm

@[simp]
theorem toMonoidHom_mapDataOfHom (f : σ.Extension →* τ.Extension)
    (hf : ∀ a, f (inl σ a) = inl τ a) (hp : ∀ x, (f x).right = p x.right) :
    (mapDataOfHom σ τ p f hf hp).toMonoidHom = f := by
  apply MonoidHom.ext
  intro x
  apply NormalizedTwoCocycle.Extension.ext
  · have h := congrArg NormalizedTwoCocycle.Extension.left
      (congrArg f (NormalizedTwoCocycle.Extension.inl_mul_sectionMap σ x))
    rw [map_mul, hf] at h
    change x.left * (f (sectionMap σ x.right)).left *
      τ (1, (f (sectionMap σ x.right)).right) = (f x).left at h
    simp only [NormalizedTwoCocycle.one_left, mul_one] at h
    change x.left * (f (sectionMap σ x.right)).left = (f x).left
    exact h
  · exact (hp x).symm

/-- The ratio of two central comparison cochains over the same base homomorphism
is a character of the source base group. -/
def mapDataRatio (d e : NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) p) : G →* A where
  toFun x := d.cochain x / e.cochain x
  map_one' := by simp
  map_mul' x y := by
    have hd := d.compatible x y
    have he := e.compatible x y
    change σ (x, y) * d.cochain (x * y) = d.cochain x * d.cochain y * τ (p x, p y) at hd
    change σ (x, y) * e.cochain (x * y) = e.cochain x * e.cochain y * τ (p x, p y) at he
    change d.cochain (x * y) / e.cochain (x * y) =
      (d.cochain x / e.cochain x) * (d.cochain y / e.cochain y)
    rw [div_mul_div_comm]
    calc
      _ = (σ (x, y) * d.cochain (x * y)) / (σ (x, y) * e.cochain (x * y)) := by simp
      _ = _ := by rw [hd, he, mul_div_mul_right_eq_div]

/-- Equality of the comparison cochains at the base coordinate gives equality
of the extension homomorphisms at the given element. -/
theorem mapDataHom_eq_of_ratio_eq_one
    (d e : NormalizedTwoCocycle.MapData σ τ (MonoidHom.id A) p)
    (x : σ.Extension) (h : mapDataRatio σ τ p d e x.right = 1) :
    d.toMonoidHom x = e.toMonoidHom x := by
  have hco : d.cochain x.right = e.cochain x.right := div_eq_one.mp h
  apply NormalizedTwoCocycle.Extension.ext
  · simp only [NormalizedTwoCocycle.MapData.toMonoidHom_left, hco]
  · rfl

end Langlands.CentralTwoCocycle
