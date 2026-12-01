import Langlands.Correspondence.Laumon.VanishingCycles

/-!
# The long exact sequence of the vanishing-cycles triangle

The vanishing-cycles triangle `Li^* K ⟶ Ψ(K) ⟶ Φ(K) ⟶ Li^* K[1]` of a complex `K` on a strict
chart is distinguished, and its cohomology sheaves form a long exact sequence
(SGA 7 XIII (1.4.2.2), pp. 97–98). Both facts hold for the chosen triangle on any morphism of a
pretriangulated category and any homological functor with a shift sequence
(`chosenCoconeTriangle_homologySequence_exact`); the chart case is
`chartVanishingTriangle_distinguished_exact`, for the cohomology functor
`DerivedCategory.homologyFunctor _ 0`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Cone

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {A : Type*} [Category A] [Abelian A] (F : C ⥤ A) [F.IsHomological] [F.ShiftSequence ℤ]

/-- The chosen distinguished triangle on a morphism `u` gives a long exact sequence for every
homological functor `F` with a shift sequence: exactness at `F_n(Y)`, at `F_n(Z)` and at
`F_{n+1}(X)`, for the connecting map `F.homologySequenceδ`. -/
theorem chosenCoconeTriangle_homologySequence_exact {X Y : C} (u : X ⟶ Y) (n₀ n₁ : ℤ)
    (h : n₀ + 1 = n₁) :
    (∀ w, (ShortComplex.mk ((F.shift n₀).map (chosenCoconeTriangle u).mor₁)
      ((F.shift n₀).map (chosenCoconeTriangle u).mor₂) w).Exact) ∧
    (∀ w, (ShortComplex.mk ((F.shift n₀).map (chosenCoconeTriangle u).mor₂)
      (F.homologySequenceδ (chosenCoconeTriangle u) n₀ n₁ h) w).Exact) ∧
    (∀ w, (ShortComplex.mk (F.homologySequenceδ (chosenCoconeTriangle u) n₀ n₁ h)
      ((F.shift n₁).map (chosenCoconeTriangle u).mor₁) w).Exact) :=
  ⟨fun _ => F.homologySequence_exact₂ _ (chosenCoconeTriangle_distinguished u) n₀,
    fun _ => F.homologySequence_exact₃ _ (chosenCoconeTriangle_distinguished u) n₀ n₁ h,
    fun _ => F.homologySequence_exact₁ _ (chosenCoconeTriangle_distinguished u) n₀ n₁ h⟩

end Cone

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- **The vanishing-cycles triangle and its long exact sequence** (SGA 7 XIII (1.4.2.2)): the
vanishing-cycles triangle of a complex `K` on `X^nr` is distinguished, and the cohomology
sheaves of its vertices form a long exact sequence. This is the first part of
`VanishingCyclesTriangleStatement`. -/
theorem chartVanishingTriangle_distinguished_exact
    (K : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f))
      Ab.{u + 1}) (condensedRingObj Λ (strictChart ι f)))) :
    chartVanishingTriangle Λ f K ∈ distTriang _ ∧
      ∀ (n₀ n₁ : ℤ) (h : n₀ + 1 = n₁),
        (∀ w, (ShortComplex.mk
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₁)
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₂)
          w).Exact) ∧
        (∀ w, (ShortComplex.mk
          (((DerivedCategory.homologyFunctor _ 0).shift n₀).map (chartVanishingTriangle Λ f K).mor₂)
          ((DerivedCategory.homologyFunctor _ 0).homologySequenceδ (chartVanishingTriangle Λ f K)
            n₀ n₁ h) w).Exact) ∧
        (∀ w, (ShortComplex.mk
          ((DerivedCategory.homologyFunctor _ 0).homologySequenceδ (chartVanishingTriangle Λ f K)
            n₀ n₁ h)
          (((DerivedCategory.homologyFunctor _ 0).shift n₁).map (chartVanishingTriangle Λ f K).mor₁)
          w).Exact) :=
  ⟨chosenCoconeTriangle_distinguished _, fun n₀ n₁ h =>
    chosenCoconeTriangle_homologySequence_exact (DerivedCategory.homologyFunctor _ 0)
      (chartSpecialization Λ f K) n₀ n₁ h⟩

end Langlands.Henniart.Laumon
