import Langlands.Algebra.PBWLeftCoinduction

/-!
# Restriction of Lie coinduced maps

For a commuting square with a common complementary Lie basis, restriction
along the bottom map identifies the two spaces of left equivariant maps.
-/

namespace Langlands.Algebra.UniversalEnveloping

open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w x y z

variable {k : Type u} [Field k]
  {𝔩 : Type v} [LieRing 𝔩] [LieAlgebra k 𝔩]
  {𝔮 : Type w} [LieRing 𝔮] [LieAlgebra k 𝔮]
  {𝔨 : Type x} [LieRing 𝔨] [LieAlgebra k 𝔨]
  {𝔤 : Type y} [LieRing 𝔤] [LieAlgebra k 𝔤]
  {E : Type z} [AddCommGroup E] [Module k E]

variable {a : 𝔩 →ₗ⁅k⁆ 𝔮} {b : 𝔩 →ₗ⁅k⁆ 𝔨}
  {j : 𝔮 →ₗ⁅k⁆ 𝔤} {i : 𝔨 →ₗ⁅k⁆ 𝔤}
  (hsq : j.comp a = i.comp b)
  (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E)

include hsq in
private theorem envelopingSquare (q : UniversalEnvelopingAlgebra k 𝔩) :
    LieEnvelopingEquiv.map j (LieEnvelopingEquiv.map a q) =
      LieEnvelopingEquiv.map i (LieEnvelopingEquiv.map b q) := by
  have h : (LieEnvelopingEquiv.map j).comp (LieEnvelopingEquiv.map a) =
      (LieEnvelopingEquiv.map i).comp (LieEnvelopingEquiv.map b) := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change LieEnvelopingEquiv.map j (LieEnvelopingEquiv.map a (ι k X)) =
      LieEnvelopingEquiv.map i (LieEnvelopingEquiv.map b (ι k X))
    simp only [LieEnvelopingEquiv.map_generator]
    exact congrArg (ι k) (DFunLike.congr_fun hsq X)
  exact DFunLike.congr_fun h q

/-- Restriction along the lower Lie homomorphism in a commuting square. -/
def restrictLeftEquivariant :
    leftEquivariantMaps j ρ →ₗ[k] leftEquivariantMaps b (ρ.comp (LieEnvelopingEquiv.map a)) where
  toFun f := ⟨f.val.comp (LieEnvelopingEquiv.map i).toLinearMap, by
    intro q X
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, AlgHom.comp_apply]
    rw [← envelopingSquare hsq q, f.property]⟩
  map_add' f g := by
    apply Subtype.ext
    ext X
    rfl
  map_smul' t f := by
    apply Subtype.ext
    ext X
    rfl

@[simp]
theorem restrictLeftEquivariant_apply (f : leftEquivariantMaps j ρ)
    (X : UniversalEnvelopingAlgebra k 𝔨) :
    (restrictLeftEquivariant hsq ρ f).val X = f.val (LieEnvelopingEquiv.map i X) :=
  rfl

/-- Restriction is bijective when the Lie bases for the two embeddings have
the same complementary part under the lower map. -/
def PBWCoinductionRestrictionStatement : Prop :=
  ∀ (k : Type u) [Field k] (𝔩 : Type v) [LieRing 𝔩] [LieAlgebra k 𝔩]
    (𝔮 : Type w) [LieRing 𝔮] [LieAlgebra k 𝔮]
    (𝔨 : Type x) [LieRing 𝔨] [LieAlgebra k 𝔨]
    (𝔤 : Type y) [LieRing 𝔤] [LieAlgebra k 𝔤]
    (E : Type z) [AddCommGroup E] [Module k E]
    (a : 𝔩 →ₗ⁅k⁆ 𝔮) (b : 𝔩 →ₗ⁅k⁆ 𝔨) (j : 𝔮 →ₗ⁅k⁆ 𝔤) (i : 𝔨 →ₗ⁅k⁆ 𝔤)
    (hsq : j.comp a = i.comp b)
    (m n r : ℕ) (b𝔩 : Module.Basis (Fin m) k 𝔩) (b𝔮 : Module.Basis (Fin n) k 𝔮)
    (c : Fin r → 𝔨) (b𝔨 : Module.Basis (Fin (m + r)) k 𝔨)
    (b𝔤 : Module.Basis (Fin (n + r)) k 𝔤),
    (∀ p, b𝔨 (Fin.castAdd r p) = b (b𝔩 p)) →
    (∀ p, b𝔨 (Fin.natAdd m p) = c p) →
    (∀ p, b𝔤 (Fin.castAdd r p) = j (b𝔮 p)) →
    (∀ p, b𝔤 (Fin.natAdd n p) = i (c p)) →
    ∀ (ρ : UniversalEnvelopingAlgebra k 𝔮 →ₐ[k] Module.End k E),
      Function.Bijective (restrictLeftEquivariant hsq ρ)

theorem pbwCoinductionRestriction : PBWCoinductionRestrictionStatement.{u, v, w, x, y, z} := by
  intro k _ 𝔩 _ _ 𝔮 _ _ 𝔨 _ _ 𝔤 _ _ E _ _ a b j i hsq m n r b𝔩 b𝔮 c b𝔨 b𝔤
    hk₁ hk₂ hg₁ hg₂ ρ
  have hRestriction (f : leftEquivariantMaps j ρ) (e : Fin r → ℕ) :
      (restrictLeftEquivariant hsq ρ f).val (complementaryPBWMonomial c e) =
        f.val (complementaryPBWMonomial (fun p => i (c p)) e) := by
    rw [restrictLeftEquivariant_apply, map_complementaryPBWMonomial]
  constructor
  · intro f g h
    let F (e : Fin r → ℕ) := f.val (complementaryPBWMonomial (fun p => i (c p)) e)
    obtain ⟨v, _, hUnique⟩ :=
      pbwLeftCoinduction k 𝔮 𝔤 E n r j b𝔮 (fun p => i (c p)) b𝔤 hg₁ hg₂ ρ F
    have hg (e : Fin r → ℕ) :
        g.val (complementaryPBWMonomial (fun p => i (c p)) e) = F e := by
      rw [← hRestriction g, ← h, hRestriction f]
    exact (hUnique f (fun _ => rfl)).trans (hUnique g hg).symm
  · intro g
    let F (e : Fin r → ℕ) := g.val (complementaryPBWMonomial c e)
    obtain ⟨f, hf, _⟩ :=
      pbwLeftCoinduction k 𝔮 𝔤 E n r j b𝔮 (fun p => i (c p)) b𝔤 hg₁ hg₂ ρ F
    obtain ⟨v, _, hUnique⟩ :=
      pbwLeftCoinduction k 𝔩 𝔨 E m r b b𝔩 c b𝔨 hk₁ hk₂
        (ρ.comp (LieEnvelopingEquiv.map a)) F
    refine ⟨f, (hUnique _ (fun e => (hRestriction f e).trans (hf e))).trans ?_⟩
    exact (hUnique g (fun _ => rfl)).symm

#check PBWCoinductionRestrictionStatement

end Langlands.Algebra.UniversalEnveloping
