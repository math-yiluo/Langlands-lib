import Langlands.Correspondence.Laumon.ClosurePowerMap
import Langlands.Correspondence.Laumon.EndFieldBaseChange
import Langlands.Correspondence.Laumon.EndTameRoots

/-!
# Tame covers become split after a power map

For algebraically closed `κ` and a finite étale cover `E` of `𝔾_m` tame at `0` and at `∞`, there
is `N ≥ 1` prime to the characteristic such that every point of `E` over
`gmEndPoint κ e ≫ (x ↦ x ^ N)`, `e ∈ {0, ∞}`, takes values in the end field
(`exists_pow_forall_fiber_mem_range`). The points of `E` over `gmEndPoint κ e` are defined over the
separable closure, and tameness puts their values in the tame closure, hence in one radical
extension `F(ϖ)`, `ϖ ^ M = t` (`exists_tameRoot_forall_fiber`); a point over the twisted point is
a point over `gmEndPoint κ e` followed by `closurePowerMap κ N`, which maps `F(ϖ)` into `F` when
`M ∣ N` (`closurePowerMap_mem_range_of_mem_adjoin`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField

namespace Langlands.Henniart.Laumon

/-- The ring map of `Spec ψ ≫ s` is that of `s` followed by `ψ`, for a ring map `ψ : Ω₁ → Ω₂` of
fields. -/
theorem pointRingHom_specMap_comp_of_ringHom {Ω₁ Ω₂ : Type u} [Field Ω₁] [Field Ω₂] {Y : Scheme.{u}}
    (ψ : Ω₁ →+* Ω₂) (s : Spec (.of Ω₁) ⟶ Y) :
    Scheme.pointRingHom (Spec.map (CommRingCat.ofHom ψ) ≫ s) =
      Scheme.pointRingHom s ≫ CommRingCat.ofHom ψ := by
  apply Spec.map_injective
  rw [Scheme.pointRingHom, Scheme.pointRingHom, Spec.map_preimage, Spec.map_comp, Spec.map_preimage,
    Category.assoc]

variable (κ : Type u) [Field κ] (N : ℕ) [NeZero N]

/-- **Points over the power map.** A point of a finite étale cover `E` over
`gmEndPoint κ e ≫ (x ↦ x ^ N)` is a point over `gmEndPoint κ e` twisted by the power map `ĵ` of
`Ω̄`. -/
theorem exists_fiber_eq_closurePowerMap (e : FourierEnd) (E : (gmOpen κ : Scheme.{u}).FiniteEtale)
    (y : (Scheme.FiniteEtale.fiber (gmEndPoint κ e ≫ gmPowMap κ N)).obj E) :
    ∃ x : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E,
      Spec.map (CommRingCat.ofHom (closurePowerMap κ N)) ≫ x.left = y.left :=
  exists_fiber_specMap_comp_eq (closurePowerMap κ N) (gmEndPoint κ e) E y.left
    ((Scheme.FiniteEtale.fiber_left_comp _ y).trans (gmEndPoint_comp_gmPowMap κ N e))

/-- The geometric point of an end factors through the separable generic closure. -/
theorem gmEndPoint_eq_specMap_comp (e : FourierEnd) :
    gmEndPoint κ e = Spec.map (CommRingCat.ofHom (endClosureInclusion κ)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (endField κ) (endGenericClosure κ))) ≫
        puncturedEndToGm κ e) := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change fieldGeometricPoint (endField κ) (endGenericClosure κ) ≫ puncturedEndToGm κ e = _
  rw [fieldGeometricPoint_eq_specAlgebraMap, Scheme.specAlgebraMap,
    algebraMap_algebraicClosure_eq (endField κ) (endGenericClosure κ)]

/-- **Points of a tame cover take values in the tame closure.** If `E` is tame at the end `e`,
the ring map of every point of the fibre of `E` at `gmEndPoint κ e` takes values in the image of
`endTameField κ`: the point is defined over the separable closure (`exists_fiber_specMap_comp_eq`),
and its values are fixed by the wild inertia. -/
theorem exists_mem_endTameField_of_isTameCoverAt (e : FourierEnd)
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt κ e E)
    (x : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E) (b : Γ(E.obj.left, ⊤)) :
    ∃ w ∈ endTameField κ, endClosureInclusion κ w = (Scheme.pointRingHom x.left).hom b := by
  have : IsSepClosed (endGenericClosure κ) := IsSepClosure.sep_closed (endField κ)
  obtain ⟨x', hx'⟩ := exists_fiber_specMap_comp_eq (endClosureInclusion κ)
    (Spec.map (CommRingCat.ofHom (algebraMap (endField κ) (endGenericClosure κ))) ≫
      puncturedEndToGm κ e) E x.left
    ((Scheme.FiniteEtale.fiber_left_comp _ x).trans (gmEndPoint_eq_specMap_comp κ e))
  set w := (Scheme.pointRingHom x'.left).hom b
  have hval : (Scheme.pointRingHom x.left).hom b = endClosureInclusion κ w := by
    rw [← hx', pointRingHom_specMap_comp_of_ringHom]
    rfl
  refine ⟨w, ?_, hval.symm⟩
  apply mem_endTameField_of_forall_wildInertia
  intro σ hσ
  have h2 := fiberRingHom_gmLocalMonodromy_smul κ e σ E x
  rw [hE σ hσ x] at h2
  have h3 := congrArg (fun φ ↦ φ.hom b) h2
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at h3
  change (Scheme.pointRingHom x.left).hom b =
    fieldGaloisLift (endField κ) (endGenericClosure κ) σ ((Scheme.pointRingHom x.left).hom b) at h3
  rw [hval] at h3
  apply (endClosureInclusion κ).injective
  rw [h3]
  exact (fieldGaloisLift_algebraMap (endField κ) (endGenericClosure κ) σ w).symm

/-- For algebraically closed `κ`, a root of unity of `Ω̄` is the image of a constant. -/
theorem mem_range_endPointConstantHom_of_pow_eq_one [IsAlgClosed κ] {M : ℕ} (hM : 0 < M)
    {ζ : AlgebraicClosure (endGenericClosure κ)} (hζ : ζ ^ M = 1) :
    ζ ∈ (endPointConstantHom κ).range := by
  have hp0 : (Polynomial.X ^ M - 1 : Polynomial κ) ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hM 1
  refine (IsAlgClosed.splits _).mem_range_of_isRoot hp0 ?_
  simp [hζ]

/-- **The power map sends the radical extension into the end field.** For algebraically closed
`κ`, a root `ϖ ^ M = t` with `M ∣ N` and `z ∈ F(ϖ)`, the element `ĵ z` of `Ω̄` lies in the image
of the end field: `ĵ ϖ` is an `M`-th root of `t ^ N`, hence `t ^ (N / M)` times a root of unity,
which is a constant. -/
theorem closurePowerMap_mem_range_of_mem_adjoin [IsAlgClosed κ] {M : ℕ} (hM : 0 < M) (hMN : M ∣ N)
    {ϖ : endGenericClosure κ}
    (hϖ : ϖ ^ M = algebraMap (endField κ) (endGenericClosure κ)
      ((endUniformizer κ .zero : endRing κ) : endField κ))
    {z : endGenericClosure κ} (hz : z ∈ (endField κ)⟮ϖ⟯) :
    closurePowerMap κ N (endClosureInclusion κ z) ∈
      (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).range := by
  set ι := endClosureInclusion κ
  set ιF := algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))
  have hF : ∀ a : endField κ, ι (algebraMap (endField κ) (endGenericClosure κ) a) = ιF a := fun a ↦
    (congrArg (fun φ : endField κ →+* _ ↦ φ a)
      (algebraMap_algebraicClosure_eq (endField κ) (endGenericClosure κ))).symm
  let S : Subfield (endGenericClosure κ) := ιF.fieldRange.comap ((closurePowerMap κ N).comp ι)
  have hSF : ∀ a : endField κ, algebraMap (endField κ) (endGenericClosure κ) a ∈ S := by
    intro a
    change closurePowerMap κ N (ι _) ∈ ιF.fieldRange
    rw [hF, closurePowerMap_algebraMap]
    exact ⟨_, rfl⟩
  have hSϖ : ϖ ∈ S := by
    obtain ⟨d, rfl⟩ := hMN
    set t : endField κ := ((endUniformizer κ .zero : endRing κ) : endField κ)
    have ht0 : ιF t ≠ 0 := (map_ne_zero _).mpr (endUniformizer_coe_ne_zero κ .zero)
    have hjt : endPowerMap κ (M * d) (NeZero.pos _) t = t ^ (M * d) :=
      endPowerMap_endUniformizer κ (M * d) _ .zero
    have hj : closurePowerMap κ (M * d) (ι ϖ) ^ M = (ιF (t ^ d)) ^ M := by
      calc closurePowerMap κ (M * d) (ι ϖ) ^ M = closurePowerMap κ (M * d) (ι (ϖ ^ M)) := by
            rw [map_pow, map_pow]
        _ = ιF (endPowerMap κ (M * d) (NeZero.pos _) t) := by
            rw [hϖ, hF, closurePowerMap_algebraMap]
        _ = (ιF (t ^ d)) ^ M := by
            rw [hjt, ← map_pow, ← pow_mul, mul_comm d M]
    have hc0 : ιF (t ^ d) ≠ 0 := by rw [map_pow]; exact pow_ne_zero _ ht0
    have hζ : (closurePowerMap κ (M * d) (ι ϖ) / ιF (t ^ d)) ^ M = 1 := by
      rw [div_pow, hj, div_self (pow_ne_zero _ hc0)]
    obtain ⟨c, hc⟩ := mem_range_endPointConstantHom_of_pow_eq_one κ hM hζ
    change closurePowerMap κ (M * d) (ι ϖ) ∈ ιF.fieldRange
    have : closurePowerMap κ (M * d) (ι ϖ) =
        (closurePowerMap κ (M * d) (ι ϖ) / ιF (t ^ d)) * ιF (t ^ d) := by
      rw [div_mul_cancel₀ _ hc0]
    rw [this, ← hc]
    exact mul_mem ⟨_, rfl⟩ ⟨_, rfl⟩
  have hle : (endField κ)⟮ϖ⟯ ≤ S.toIntermediateField hSF :=
    IntermediateField.adjoin_simple_le_iff.mpr hSϖ
  obtain ⟨y, hy⟩ := hle hz
  exact ⟨y, hy⟩

/-- The ring map of the geometric point of an end takes values in the image of the end field. -/
theorem pointRingHom_gmEndPoint_mem (e : FourierEnd) (a : Γ((gmOpen κ : Scheme.{u}), ⊤)) :
    ∃ c : endField κ, endClosureInclusion κ (algebraMap (endField κ) (endGenericClosure κ) c) =
      (Scheme.pointRingHom (gmEndPoint κ e)).hom a := by
  refine ⟨(Scheme.pointRingHom (puncturedEndToGm κ e)).hom a, ?_⟩
  rw [gmEndPoint_eq_specMap_comp, pointRingHom_specMap_comp_of_ringHom,
    pointRingHom_specMap_comp_of_ringHom]
  rfl

/-- **One radical extension for all the values.** For algebraically closed `κ` and `E` tame at the
end `e`, there is a root `ϖ ^ M = t` with `M ≥ 1` prime to the characteristic such that every
point of the fibre of `E` at `gmEndPoint κ e` takes values in `F(ϖ)`: the fibre is finite and
`Γ(E)` is a finitely generated algebra over `Γ(𝔾_m)`, whose values lie in `F`. -/
theorem exists_tameRoot_forall_fiber [IsAlgClosed κ] (e : FourierEnd)
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) (hE : IsTameCoverAt κ e E) :
    ∃ (M : ℕ) (ϖ : endGenericClosure κ), 0 < M ∧ ¬ ringChar κ ∣ M ∧
      ϖ ^ M = algebraMap (endField κ) (endGenericClosure κ)
        ((endUniformizer κ .zero : endRing κ) : endField κ) ∧
      ∀ (x : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E) (b : Γ(E.obj.left, ⊤)),
        ∃ w ∈ (endField κ)⟮ϖ⟯, endClosureInclusion κ w = (Scheme.pointRingHom x.left).hom b := by
  classical
  have : IsFinite E.obj.hom := E.property
  have : IsAffine ((Functor.fromPUnit (gmOpen κ : Scheme.{u})).obj E.obj.right) :=
    inferInstanceAs (IsAffine (gmOpen κ : Scheme.{u}))
  let _alg : Algebra Γ((gmOpen κ : Scheme.{u}), ⊤) Γ(E.obj.left, ⊤) :=
    E.obj.hom.appTop.hom.toAlgebra
  have hfin : E.obj.hom.appTop.hom.Finite := E.obj.hom.finite_app ⊤ (isAffineOpen_top _)
  have : Algebra.FiniteType Γ((gmOpen κ : Scheme.{u}), ⊤) Γ(E.obj.left, ⊤) :=
    hfin.finiteType
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := Γ((gmOpen κ : Scheme.{u}), ⊤))
    (A := Γ(E.obj.left, ⊤))
  have hw := fun (x : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E) (g : G) ↦
    exists_mem_endTameField_of_isTameCoverAt κ e E hE x g
  choose w hwT hwι using hw
  have hT : (Set.range fun p : (Scheme.FiniteEtale.fiber (gmEndPoint κ e)).obj E × G ↦
      w p.1 p.2).Finite := Set.finite_range _
  obtain ⟨M, ϖ, hM, hp, hϖ, hsub⟩ := exists_tameRoot_of_finite κ hT (by
    rintro _ ⟨p, rfl⟩
    exact hwT p.1 p.2)
  refine ⟨M, ϖ, hM, hp, hϖ, fun x b ↦ ?_⟩
  let R : Subring Γ(E.obj.left, ⊤) :=
    ((endField κ)⟮ϖ⟯.toSubring.map (endClosureInclusion κ)).comap (Scheme.pointRingHom x.left).hom
  let S : Subalgebra Γ((gmOpen κ : Scheme.{u}), ⊤) Γ(E.obj.left, ⊤) :=
    { R with
      algebraMap_mem' := fun a ↦ by
        obtain ⟨c, hc⟩ := pointRingHom_gmEndPoint_mem κ e a
        refine ⟨algebraMap (endField κ) (endGenericClosure κ) c, ?_, ?_⟩
        · exact (endField κ)⟮ϖ⟯.algebraMap_mem c
        · rw [hc, ← appTop_comp_fiberRingHom (gmEndPoint κ e) x]
          rfl }
  have hGS : (G : Set Γ(E.obj.left, ⊤)) ⊆ S := by
    intro g hg
    exact ⟨w x ⟨g, hg⟩, hsub ⟨(x, ⟨g, hg⟩), rfl⟩, hwι x ⟨g, hg⟩⟩
  have hb : b ∈ S := by
    have := Algebra.adjoin_le hGS
    rw [hG] at this
    exact this trivial
  obtain ⟨y, hy, hyb⟩ := hb
  exact ⟨y, hy, hyb⟩

end Langlands.Henniart.Laumon

namespace Langlands.Henniart.Laumon

/-- **Tame covers split after a power map** (the points form). For algebraically closed `κ` and a
finite étale cover `E` of `𝔾_m` tame at `0` and at `∞`, there is `N ≥ 1` prime to the
characteristic such that every point of `E` over `gmEndPoint κ e ≫ (x ↦ x ^ N)`, `e ∈ {0, ∞}`,
takes values in the end field. -/
theorem exists_pow_forall_fiber_mem_range (κ : Type u) [Field κ] [IsAlgClosed κ]
    (E : (gmOpen κ : Scheme.{u}).FiniteEtale) (h0 : IsTameCoverAt κ .zero E)
    (hinf : IsTameCoverAt κ .infinity E) :
    ∃ (N : ℕ) (_ : NeZero N) (_ : ¬ ringChar κ ∣ N), ∀ e : FourierEnd, (e = .zero ∨ e = .infinity) →
      ∀ (y : (Scheme.FiniteEtale.fiber (gmEndPoint κ e ≫ gmPowMap κ N)).obj E)
        (b : Γ(E.obj.left, ⊤)), (Scheme.pointRingHom y.left).hom b ∈
          (algebraMap (endField κ) (AlgebraicClosure (endGenericClosure κ))).range := by
  obtain ⟨M₀, ϖ₀, hM₀, hp₀, hϖ₀, h₀⟩ := exists_tameRoot_forall_fiber κ .zero E h0
  obtain ⟨M₁, ϖ₁, hM₁, hp₁, hϖ₁, h₁⟩ := exists_tameRoot_forall_fiber κ .infinity E hinf
  have hN : NeZero (M₀ * M₁) := ⟨(Nat.mul_pos hM₀ hM₁).ne'⟩
  have hp : ¬ ringChar κ ∣ M₀ * M₁ := by
    rw [← CharP.cast_eq_zero_iff κ (ringChar κ)] at hp₀ hp₁ ⊢
    rw [Nat.cast_mul]
    exact mul_ne_zero hp₀ hp₁
  refine ⟨M₀ * M₁, hN, hp, fun e he y b ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_fiber_eq_closurePowerMap κ (M₀ * M₁) e E y
  have hval : (Scheme.pointRingHom y.left).hom b =
      closurePowerMap κ (M₀ * M₁) ((Scheme.pointRingHom x.left).hom b) := by
    rw [← hx, pointRingHom_specMap_comp_of_ringHom]
    rfl
  rcases he with rfl | rfl
  · obtain ⟨w, hw, hwx⟩ := h₀ x b
    rw [hval, ← hwx]
    exact closurePowerMap_mem_range_of_mem_adjoin κ (M₀ * M₁) hM₀ (dvd_mul_right M₀ M₁) hϖ₀ hw
  · obtain ⟨w, hw, hwx⟩ := h₁ x b
    rw [hval, ← hwx]
    exact closurePowerMap_mem_range_of_mem_adjoin κ (M₀ * M₁) hM₁ (dvd_mul_left M₁ M₀) hϖ₁ hw

end Langlands.Henniart.Laumon
