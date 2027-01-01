import Langlands.Endoscopy.CoTempered.ArthurSlices

/-! # Restricting a regular operator to a subgroup with an inert tensor factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining
open scoped TensorProduct
universe g h r s u v t

/-- Compatibility of regular operators along a continuous homomorphism.
The smooth character accounts for the change of normalizing modulus. -/
structure ArthurAction.SubgroupData
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {U' : Type v} [AddCommGroup U'] [Module ℂ U']
    {W : Type t} [AddCommGroup W] [Module ℂ W] {a : Module.End ℂ U} {b : Module.End ℂ U'}
    (A : ArthurAction.{g,r,u} G a) (B : ArthurAction.{h,s,v} H b)
    (j : H →* G) (e : W ⊗[ℂ] B.V ≃ₗ[ℂ] A.V) where
  cont : Continuous j
  compact : ∀ k : B.C.K, j k ∈ A.C.K
  parabolic : ∀ q : B.D.P, j q ∈ A.D.P
  direction : ∀ q : B.D.P, A.C.direction (A.D.split.projection
    ⟨j q, parabolic q⟩) = B.C.direction (B.D.split.projection q)
  p : A.D.P
  rep : A.w.rep⁻¹ = p.val * j B.w.rep⁻¹
  radical : ∀ v : B.D.N, j v ∈ A.D.N
  ι : B.w.domain → A.w.domain
  quotient : ∀ v : B.D.N, ι (Quotient.mk _ v) =
    Quotient.mk _ (⟨j v, radical v⟩ : A.D.N)
  matchLine : A.C.MatchesWeyl B.C ι A.c B.c
  levi : B.D.M →* A.D.M
  continuous : Continuous levi
  equivariant : ∀ m u v, e (u ⊗ₜ[ℂ] B.π m v) =
    A.π (levi m) (e (u ⊗ₜ[ℂ] v))
  extension : ∀ u v, A.extension (A.correction p (e (u ⊗ₜ[ℂ] v))) =
    e (u ⊗ₜ[ℂ] B.extension v)
  δ : H →* ℂˣ
  smooth : IsOpen (δ.ker : Set H)
  weight : ∀ v : B.D.N, δ (B.w.rep⁻¹ * v) = 1
  covariance : ∀ (q : B.D.P) z,
    A.correction ⟨j q, parabolic q⟩ (e z) =
      (δ q.val : ℂ) • e (TensorProduct.map LinearMap.id (B.correction q) z)

/-- Restriction to the subgroup gives faithful tensor coordinates and the
operator comparison at compact translates. Triviality on the subgroup
then implies triviality of the full operator. -/
def ArthurSubgroupStatement : Prop :=
  ∀
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H] [NonarchimedeanGroup H]
    {U : Type u} [AddCommGroup U] [Module ℂ U] {U' : Type v} [AddCommGroup U'] [Module ℂ U']
    {W : Type t} [AddCommGroup W] [Module ℂ W] {a : Module.End ℂ U} {b : Module.End ℂ U'}
    {A : ArthurAction.{g,r,u} G a} {B : ArthurAction.{h,s,v} H b}
    {j : H →* G} {e : W ⊗[ℂ] B.V ≃ₗ[ℂ] A.V} (D : A.SubgroupData B j e),
    (∃ view : U →ₗ[ℂ] (G → W ⊗[ℂ] U'), Function.Injective view ∧
      (∀ f x y, A.value (j y * x) f = (D.δ y : ℂ) •
        e (TensorProduct.map LinearMap.id (B.value y) (view f x))) ∧
      ∀ f (k : A.C.K), view (a f) k = TensorProduct.map LinearMap.id b (view f k)) ∧
    (b = LinearMap.id → a = LinearMap.id)

end Langlands.Endoscopy.CoTempered
