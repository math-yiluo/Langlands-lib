import Langlands.Endoscopy.MW.ParabolicDescent
import Langlands.Endoscopy.MW.ParabolicProof
import Langlands.GroupScheme.Rational.MinimalParabolicConjugacyProof
import Langlands.GroupScheme.Rational.ParabolicContainsMinimalProof
import Langlands.GroupScheme.Rational.ParabolicConnectedConjugacy
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Absolute.ParabolicFieldExtensionProof
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.RelativeLevi.ConjugatorBaseChange

/-! # Descent for a twisted parabolic pair -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.MW.ParabolicPair

open SimultaneousTransfer SubgroupFunctor

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G P B : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {T : Over (Spec (CommRingCat.of F))}

theorem twistedNormalizer_iff_conjugator (i : P ⟶ G) (p : T ⟶ G.X) :
    p ∈ twistedNormalizer θ (range i) T ↔
      RelativeLevi.IsRangeConjugator (i ≫ θ.hom) i p := by
  constructor
  · intro hp V a x
    rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff]
    have h := hp V a (((a ≫ p)⁻¹ * x * (a ≫ p)) ≫ θ.inv.hom.hom)
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id,
      ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] at h
    exact h
  · intro hp V a x
    have h := hp V a ((a ≫ p) * (x ≫ θ.hom.hom.hom) * (a ≫ p)⁻¹)
    rw [MaximalTorusParameterExistence.mem_range_comp_iso_iff, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel, one_mul, inv_mul_cancel_right, Category.assoc, ← Grp.comp_hom_hom,
      Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id] at h
    exact h

/-- If a parabolic contains a Borel and its conjugate, the conjugating
element lies in the parabolic. -/
private theorem mem_of_two_borels [IsAlgClosed F] (hG : IsConnectedReductive G)
    (i : P ⟶ G) (hi : IsParabolicSubgroup i) (j : B ⟶ G) (hj : IsBorelSubgroup j)
    (n : rationalPoints G) (h₁ : range j ≤ range i)
    (h₂ : range (j ≫ (G.innerIso n).hom) ≤ range i) :
    n ∈ (range i).carrier (Over.mk (𝟙 _)) := by
  have := hG.smooth
  have := hG.isAffineHom
  have := hG.connectedSpace
  have := hi.smooth
  have := parabolicConnected F G P i hi
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have : IsAffineHom P.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : IsClosedImmersion j.hom.hom.left := hj.isClosedSubgroup
  have : Mono j.hom.hom := Over.mono_of_mono_left _
  have hj' := hj.comp_iso (G.innerIso n)
  have : IsClosedImmersion (j ≫ (G.innerIso n).hom).hom.hom.left := hj'.isClosedSubgroup
  have : Mono (j ≫ (G.innerIso n).hom).hom.hom := Over.mono_of_mono_left _
  obtain ⟨f, hf⟩ := exists_factor_of_range_le h₁
  obtain ⟨f', hf'⟩ := exists_factor_of_range_le h₂
  have hfB : IsBorelSubgroup f := .of_comp hi.isClosedSubgroup (by rwa [hf])
  have hfB' : IsBorelSubgroup f' := .of_comp hi.isClosedSubgroup (by rwa [hf'])
  obtain ⟨p, φ, hp⟩ := (borelConjugacy F P).2 B B f' f hfB' hfB
  let q := p ≫ i.hom.hom
  have hq : j ≫ (G.innerIso (q * n)).hom = φ.hom ≫ j := by
    rw [innerIso_mul_hom, ← Category.assoc, ← hf', Category.assoc, ← innerIso_hom_comp i p,
      ← Category.assoc, hp, Category.assoc, hf]
  have hqn : q * n ∈ (range j).carrier (Over.mk (𝟙 _)) := by
    rw [← borelNormalizer F G B j hj]
    exact normalizer_carrier_le_pointNormalizer _ _ (mem_normalizer_range_of_innerIso φ hq)
  have hqP : q ∈ (range i).carrier (Over.mk (𝟙 _)) := ⟨p, rfl⟩
  simpa only [inv_mul_cancel_left] using
    ((range i).carrier _).mul_mem (((range i).carrier _).inv_mem hqP) (h₁ _ hqn)

private theorem eq_of_conjugate [IsAlgClosed F] (hG : IsConnectedReductive G)
    (i i' : P ⟶ G) (hi : IsParabolicSubgroup i) (j : B ⟶ G) (hj : IsBorelSubgroup j)
    (h₁ : range j ≤ range i) (h₂ : range j ≤ range i') (n : rationalPoints G)
    (hn : range i = range (i' ≫ (G.innerIso n).hom)) :
    range i = range i' := by
  have hn' := mem_of_two_borels hG i hi j hj n h₁
    ((range_comp_mono h₂ _).trans hn.ge)
  apply (range_comp_iso_eq_iff i i' (G.innerIso n)).mp
  rw [range_comp_innerIso_eq ((range i).le_normalizer _ hn')]
  exact hn

variable (A : ParabolicPair G)

theorem geometric_origin :
    (A.parabolicPoints θ (Over.mk (toAlgebraicClosure F))).Nonempty ↔
      Nonempty (A.Origin θ) := by
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨Q, j, hj, hji⟩ :=
      parabolicContainsMinimalStatement F G A.reductive A.P A.i A.parabolic
    obtain ⟨g, e, he⟩ := minimalParabolicConjugacy F G A.reductive Q Q
      (j ≫ θ.hom) j (hj.comp_iso θ) hj
    let k := (A.i ≫ θ.hom) ≫ (G.innerIso g).hom
    have hjk : range j ≤ range k := by
      have h := range_comp_mono (range_comp_mono hji θ.hom) (G.innerIso g).hom
      rw [he, range_iso_comp] at h
      exact h
    let b := toAlgebraicClosure F
    let R := GroupScheme.baseChange b
    obtain ⟨B, l, f, hl, hf⟩ := hj.1.exists_isBorelSubgroup
    have hlQ : range l ≤ range (R.map j) := range_le_of_factor f hf
    have hli : range l ≤ range (R.map A.i) := by
      apply hlQ.trans
      rw [range_baseChangeHom, range_baseChangeHom]
      exact baseChange_mono b hji
    have hlk : range l ≤ range (R.map k) := by
      apply hlQ.trans
      rw [range_baseChangeHom, range_baseChangeHom]
      exact baseChange_mono b hjk
    let n := (baseChangeBasePointsEquiv b G).symm z
    let t := baseChangeBasePoint b G g
    have hn : range (R.map A.i) = range (R.map k ≫ ((R.obj G).innerIso (n * t⁻¹)).hom) := by
      have hz' := (RelativeLevi.isRangeConjugator_iff_range_baseChange_eq _ _ _ _).mp
        ((twistedNormalizer_iff_conjugator A.i z).mp hz)
      rw [show k = (A.i ≫ θ.hom) ≫ (G.innerIso g).hom from rfl, Functor.map_comp,
        baseChange_innerIso_hom, innerIso_mul_hom, innerIso_inv_hom, Category.assoc,
        Iso.hom_inv_id_assoc]
      exact hz'
    have hk : Mono k.hom.hom := by
      have := A.mono_i
      have : IsIso θ.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso θ).hom)
      have : IsIso (G.innerIso g).hom.hom.hom :=
        (inferInstance : IsIso ((Grp.forget _).mapIso (G.innerIso g)).hom)
      rw [show k = (A.i ≫ θ.hom) ≫ (G.innerIso g).hom from rfl,
        Grp.comp_hom_hom, Grp.comp_hom_hom]
      infer_instance
    have := A.mono_i
    apply A.exists_origin_of_parabolic
    refine ⟨g, (twistedNormalizer_iff_conjugator A.i g).mpr ?_⟩
    rw [RelativeLevi.isRangeConjugator_iff_range_eq]
    apply range_eq_of_baseChange_eq b A.i k
    rw [← range_baseChangeHom, ← range_baseChangeHom]
    exact eq_of_conjugate (connectedReductiveFieldExtensionStatement F (AlgebraicClosure F)
      G A.reductive) (R.map A.i) (R.map k)
      (parabolicFieldExtensionStatement F (AlgebraicClosure F) G A.reductive A.P A.i A.parabolic)
      l hl hli hlk _ hn
  · rintro ⟨o⟩
    refine ⟨_, (A.parabolic_iff o (G.constantPoint o.z _)).mpr ?_⟩
    rw [mul_inv_cancel]
    exact Subgroup.one_mem _

private theorem normalizes_of_action {U : Over (Spec (CommRingCat.of F))}
    (m : U ⟶ G.X) (D : SubgroupFunctor G)
    (h : ∀ (V : Over (Spec (CommRingCat.of F))) (b : V ⟶ U) (x : V ⟶ G.X),
      (b ≫ m) * x * (b ≫ m)⁻¹ ∈ D.carrier V ↔ x ∈ D.carrier V) :
    m ∈ D.normalizer.carrier U := by
  intro V b x hx
  refine ⟨(h V b x).mpr hx, (h V b _).mp ?_⟩
  rwa [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right]

theorem actsThrough_of_mem (hi : GeometricallyInner θ) {p : T ⟶ G.X}
    (hp : p ∈ A.leviPoints θ T) : ActsThrough θ (range A.m) p := by
  obtain ⟨z, hz⟩ := hi
  intro U a c
  let m := (a ≫ p) * (c ≫ z)⁻¹
  have he (V : Over (Spec (CommRingCat.of F))) (b : V ⟶ U) (x : V ⟶ G.X) :
      (b ≫ a ≫ p) * (x ≫ θ.hom.hom.hom) * (b ≫ a ≫ p)⁻¹ =
        (b ≫ m) * x * (b ≫ m)⁻¹ := by
    have h := hz V (b ≫ c) x
    rw [Category.assoc] at h
    unfold m
    conv_rhs => rw [← h]
    rw [MonObj.comp_mul, GrpObj.comp_inv, mul_inv_rev, inv_inv]
    simp only [mul_assoc, inv_mul_cancel_left]
  refine ⟨m, (A.joint_iff m).mp ⟨normalizes_of_action m _ ?_,
    normalizes_of_action m _ ?_⟩, he⟩
  · intro V b x
    rw [← he, ← Category.assoc b a p]
    exact hp.1 V (b ≫ a) x
  · intro V b x
    rw [← he, ← Category.assoc b a p]
    exact hp.2 V (b ≫ a) x

theorem mem_of_actsThrough (o : A.Origin θ) {p : T ⟶ G.X}
    (hp : ActsThrough θ (range A.m) p) : p ∈ A.leviPoints θ T := by
  let d := toAlgebraicClosure F
  let V := (Over.pullback d).obj T
  let U := (Over.map d).obj V
  let a : U ⟶ T := Over.homMk (pullback.fst T.hom d) pullback.condition
  let c : U ⟶ Over.mk d := Over.homMk V.hom (by simp [U])
  have : EffectiveEpi a.left := by
    change EffectiveEpi (pullback.fst T.hom d)
    infer_instance
  obtain ⟨m, hm, he⟩ := hp U a c
  have h (D : SubgroupFunctor G) (hD : m ∈ D.carrier U) :
      a ≫ p ∈ twistedNormalizer θ D U := by
    intro W b x
    have hm' := D.comp_mem b hD
    rw [he, (D.carrier W).mul_mem_cancel_right ((D.carrier W).inv_mem hm'),
      (D.carrier W).mul_mem_cancel_left hm']
  have hm' : m ∈ (range A.i).carrier U := by
    rw [mem_range] at hm ⊢
    obtain ⟨y, rfl⟩ := hm
    exact ⟨y ≫ A.l.hom.hom, by rw [ParabolicPair.m, Grp.comp_hom_hom, Category.assoc]⟩
  have := A.mono_m
  rw [A.levi_iff o]
  apply mem_range_of_comp_mem_range A.m a
  rw [MonObj.comp_mul, GrpObj.comp_inv, constantPoint_naturality, ← A.levi_iff o]
  exact ⟨h _ hm', h _ hm⟩

theorem inner_origin (hi : GeometricallyInner θ) : Nonempty (A.Origin θ) := by
  obtain ⟨z, hz⟩ := hi
  apply A.geometric_origin.mp
  refine ⟨z, ?_⟩
  intro U a x
  rw [hz]

theorem inner_levi_iff (hi : GeometricallyInner θ) (T : Over (Spec (CommRingCat.of F)))
    (p : T ⟶ G.X) :
    p ∈ A.leviPoints θ T ↔ ActsThrough θ (range A.m) p := by
  obtain ⟨o⟩ := A.inner_origin hi
  exact ⟨A.actsThrough_of_mem hi, A.mem_of_actsThrough o⟩

end Langlands.Endoscopy.MW.ParabolicPair

namespace Langlands.Endoscopy.MW

theorem parabolicDescent : ParabolicDescentStatement.{u} := by
  intro F _ G A θ
  refine ⟨A.geometric_origin, fun hi => ⟨A.inner_origin hi, A.inner_levi_iff hi, ?_⟩⟩
  intro B h
  funext T
  ext p
  rw [A.inner_levi_iff hi, B.inner_levi_iff hi, h]

end Langlands.Endoscopy.MW
