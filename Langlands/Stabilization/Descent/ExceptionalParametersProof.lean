import Langlands.Stabilization.Descent.ExceptionalParameters

/-! # Localization through a central parameter -/

noncomputable section

open scoped Classical

namespace Langlands.Stabilization.Descent

open Global StableParameters

namespace StableParameters

variable {k : Type} [Field k] {C : Coordinates k}

/-- With full connected Weyl group, the correction term absorbs the cocycle. -/
theorem Pair.same_class_at_centre (p q : Pair C) (hc : C.central q.mu = ⊤)
    (h : p.mu = q.mu) : p.classOf = q.classOf := by
  apply Quot.sound
  refine ⟨1, by simpa using h, fun σ => ⟨q.omega σ * (p.omega σ)⁻¹, ?_, ?_⟩⟩
  · rw [hc]
    exact Subgroup.mem_top _
  · simp

/-- For a fixed point, equality with the given torus parameter descends
through the quotient even on the locus of arbitrary cocycles. -/
theorem Pair.mu_of_class_eq (p q : Pair C) (hf : ∀ w, C.act w q.mu = q.mu)
    (h : p.classOf = q.classOf) : p.mu = q.mu := by
  let test : Stab C → Prop := Quot.lift (fun x : Pair C => x.mu = q.mu) (by
    rintro x y ⟨w, hw, _⟩
    apply propext
    rw [← hw]
    exact ⟨fun e => by rw [e, hf], fun e => (C.act w).injective (e.trans (hf w).symm)⟩)
  change test p.classOf
  rw [h]
  exact (rfl : q.mu = q.mu)

/-- Any choice of a central origin for each class gives an injection into `C.E`. -/
theorem FullCentre.finite (hc : FullCentre C) : (centralClasses C).Finite := by
  have origin (x : ↥(centralClasses C)) : ∃ e : C.E, ∃ p : Pair C,
      p.classOf = x.val ∧ p.mu = C.present 1 e := by
    obtain ⟨p, hp, ⟨e, he⟩, _⟩ := x.property
    exact ⟨e, p, hp, he⟩
  choose e p h using origin
  let : Finite C.E := hc.1
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective e
  intro x y he
  apply Subtype.ext
  rw [← (h x).1, ← (h y).1]
  exact (p x).same_class_at_centre (p y) (by rw [(h y).2, hc.2.2])
    (by rw [(h x).2, (h y).2, he])

end StableParameters

namespace GeometricCoefficients.Input.Parameters

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A : Input F V} {P : A.Parameters}

/-- Finiteness at the source and in the product over the places in `V`. -/
theorem CentreCompatibility.finite (hc : P.CentreCompatibility) :
    P.exceptional.Finite ∧ P.exceptionalV.Finite := by
  by_cases h : A.X.Particular
  · obtain ⟨hg, hl, _⟩ := hc h
    refine ⟨hg.finite.subset (fun _ hx => hx.2), ?_⟩
    let _ (v : V) : Finite ↥(centralClasses (P.target v)) := (hl v).finite.to_subtype
    let f : ↥P.exceptionalV → ∀ v : V, ↥(centralClasses (P.target v)) :=
      fun x v => ⟨x.val v, x.property.2 v⟩
    exact Set.finite_coe_iff.mp (Finite.of_injective f (fun _ _ e =>
      Subtype.ext (funext fun v => congrArg Subtype.val (congrFun e v))))
  · simp [exceptional, exceptionalV, h]

/-- An exceptional parameter localizes to an exceptional parameter and is the
only global parameter with that localization. -/
theorem CentreCompatibility.rigid (hc : P.CentreCompatibility) (x : P.Param)
    (hx : x ∈ P.exceptional) : P.loc x ∈ P.exceptionalV ∧
      ∀ y, P.loc y = P.loc x → y = x := by
  obtain ⟨h, p, rfl, ⟨e, he⟩, hg⟩ := hx
  obtain ⟨hs, ht, hi, htors, _⟩ := hc h
  have hlocal (v : V) : ∃ e', (P.restriction v).torus p.mu = (P.target v).present 1 e' :=
    he.symm ▸ htors v e
  constructor
  · refine ⟨h, fun v => ⟨(P.restriction v).onPair p, rfl, hlocal v, fun σ => ?_⟩⟩
    have hr := (P.restriction v).galAct σ p.mu
    rw [(P.isRestriction v).2, map_one, Equiv.Perm.one_apply, hg] at hr
    exact hr
  · intro y
    refine Quot.inductionOn y (fun q hq => ?_)
    obtain ⟨v₀⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    let v : V := ⟨Sum.inl v₀, A.arch v₀⟩
    obtain ⟨e', he'⟩ := hlocal v
    apply q.same_class_at_centre p (by rw [he, hs.2.2])
    apply hi v
    apply ((P.restriction v).onPair q).mu_of_class_eq ((P.restriction v).onPair p)
    · intro w
      change (P.target v).act w ((P.restriction v).torus p.mu) = _
      rw [he', (ht v).2.1]
      exact he'.symm
    · exact congrFun hq v

end GeometricCoefficients.Input.Parameters

namespace GeometricCoefficients.System.Parameters

universe u

/-- The exceptional loci and the two reductions of MW VII.3.5(ii) and VII.3.6
under centre compatibility and the two localization identities. -/
theorem exceptionalParameters : ExceptionalParametersStatement.{u} := by
  intro F _ _ V S P hc ha he
  refine ⟨fun i => ⟨(hc i).finite.1, (hc i).finite.2, (hc i).rigid⟩, ?_⟩
  intro hoff
  constructor
  · intro i O hO
    refine (he i O).2.symm.trans ((finsum_mem_congr rfl ?_).trans (ha i O).2)
    intro x hx
    apply hoff i x
    intro h
    exact hO ((show (P.data i).loc x = (P.data i).chiV O from hx) ▸ ((hc i).rigid x h).1)
  · intro hon i x
    by_cases hx : x ∈ (P.data i).exceptional
    · obtain ⟨_, _, _, _, realize⟩ := hc i hx.1
      obtain ⟨O, hO⟩ := realize x hx
      have e : (P.data i).loc x = (P.data i).chiV O := hO
      obtain ⟨hlocal, hrigid⟩ := (hc i).rigid x hx
      have hs : (P.data i).fibre O = {x} := by
        ext y
        exact ⟨fun hy => hrigid y (Eq.trans hy e.symm),
          fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ hO⟩
      have h := (he i O).2.trans ((hon i O (e ▸ hlocal)).trans (ha i O).2.symm)
      rwa [hs, finsum_mem_singleton, finsum_mem_singleton] at h
    · exact hoff i x hx

end GeometricCoefficients.System.Parameters

end Langlands.Stabilization.Descent
