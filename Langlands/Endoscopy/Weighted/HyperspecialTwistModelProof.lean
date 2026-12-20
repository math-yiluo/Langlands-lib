import Langlands.Endoscopy.Weighted.HyperspecialTwistModel
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsionProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof
import Langlands.Endoscopy.Weighted.TwistCentralLiftsProof
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.PrimeToFixedProof
import Langlands.GroupScheme.IntegralModel.SmoothHomExtension
import Langlands.GroupScheme.ClosedSubgroupMonomorphism

/-! # Construction of the integral model of a twisted point -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison LocalGalois.Separable

universe u v w

namespace HyperspecialTwist

section Groups

variable {Γ G D X C : Type*} [Group Γ] [Group G] [Group D] [CommGroup C]
  [MulDistribMulAction Γ G] [MulDistribMulAction Γ D]

/-- A full orbit of a central element has reversed product killed by the
same exponent. Repeating the orbit that many times gives a period. -/
private theorem periodic_center (s : Γ) (z : G) (hz : z ∈ Subgroup.center G)
    {n r : ℕ} (hn : 0 < n) (hfix : (s ^ n) • z = z) (hr : 0 < r) (hord : z ^ r = 1) :
    PeriodicDefect s z := by
  let f : G → G := fun x => s • x * z
  have torsion (i : ℕ) : (f^[i] 1) ^ r = 1 := by
    induction i with
    | zero => exact one_pow _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change (s • f^[i] 1 * z) ^ r = 1
      have comm : Commute (s • f^[i] 1) z := Subgroup.mem_center_iff.mp hz _
      rw [comm.mul_pow, ← smul_pow', ih, hord, smul_one, one_mul]
  have fix (i : ℕ) : (s ^ n) • f^[i] 1 = f^[i] 1 := by
    induction i with
    | zero => exact smul_one _
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      change (s ^ n) • (s • f^[i] 1 * z) = s • f^[i] 1 * z
      rw [smul_mul', hfix, ← mul_smul, ← pow_succ, pow_succ', mul_smul, ih]
  have translate (i : ℕ) (x : G) : f^[i] x = (s ^ i) • x * f^[i] 1 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' f i 1, ih]
      change s • ((s ^ i) • x * f^[i] 1) * z = (s ^ (i + 1)) • x * (s • f^[i] 1 * z)
      rw [smul_mul', ← mul_smul, ← pow_succ', mul_assoc]
  have blocks (d : ℕ) : f^[n * d] 1 = (f^[n] 1) ^ d := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, translate n, fix, ih, pow_succ]
  exact ⟨n * r, Nat.mul_pos hn hr, (blocks r).trans (torsion n)⟩

/-- Pull the vanishing of a reversed product back through an equivariant injection. -/
private theorem periodic_of_map (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d) (s : Γ) (d : D)
    (h : PeriodicDefect s (j d)) : PeriodicDefect s d := by
  obtain ⟨n, hn, hprod⟩ := h
  have hs : Function.Semiconj j (fun x : D => s • x * d) (fun x : G => s • x * j d) :=
    fun x => (map_mul j _ _).trans (congrArg (· * j d) (he s x))
  refine ⟨n, hn, hj ?_⟩
  rw [hs.iterate_right n 1, map_one, hprod]

private theorem mem_kernel {I N : Subgroup G} (q : I →* C) (hk : q.ker.map I.subtype = N)
    (a : I) : q a = 1 ↔ a.val ∈ N := by
  rw [← hk, Subgroup.mem_map]
  constructor
  · exact fun ha => ⟨a, ha, rfl⟩
  · rintro ⟨b, hb, e⟩
    exact (show b = a from Subtype.ext e) ▸ (show q b = 1 from hb)

/-- Descent of Frobenius along the specified component presentation. -/
private theorem descend {I N : Subgroup G} (q : I →* C) (hq : Function.Surjective q)
    (hk : q.ker.map I.subtype = N)
    (hI : ∀ (t : Γ) (a : I), t • a.val ∈ I) (hN : ∀ (t : Γ), ∀ x ∈ N, t • x ∈ N)
    (s : Γ) : ∃ σ : C ≃* C, ∀ a : I, q ⟨s • a.val, hI s a⟩ = σ (q a) := by
  let act (t : Γ) : I →* I := {
    toFun := fun a => ⟨t • a.val, hI t a⟩
    map_one' := Subtype.ext (smul_one t)
    map_mul' := fun a b => Subtype.ext (smul_mul' t a.val b.val) }
  have hact (t : Γ) : q.ker ≤ (q.comp (act t)).ker := by
    intro a ha
    exact (mem_kernel q hk (act t a)).mpr (hN t _ ((mem_kernel q hk a).mp ha))
  let g (t : Γ) := q.liftOfSurjective hq ⟨q.comp (act t), hact t⟩
  have hg (t : Γ) (a : I) : g t (q a) = q (act t a) := by
    simp only [g, MonoidHom.liftOfSurjective, MonoidHom.liftOfRightInverse_comp_apply,
      MonoidHom.comp_apply]
  have hinv (t : Γ) (c : C) : g t⁻¹ (g t c) = c := by
    obtain ⟨a, rfl⟩ := hq c
    rw [hg, hg, show act t⁻¹ (act t a) = a from Subtype.ext (inv_smul_smul t a.val)]
  let σ : C ≃* C := {
    toFun := g s
    invFun := g s⁻¹
    left_inv := hinv s
    right_inv := fun c => by simpa only [inv_inv] using hinv s⁻¹ c
    map_mul' := map_mul (g s) }
  exact ⟨σ, fun a => (hg s a).symm⟩

private theorem stable_isotropy (j : D →* G) (τ : G →* G)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d)
    (hτ : ∀ (t : Γ) (a : G), τ (t • a) = t • τ a) (t : Γ) :
    ∀ a : twistIsotropy τ j.range, t • a.val ∈ twistIsotropy τ j.range := by
  let I := twistIsotropy τ j.range
  have h : I ≤ I.comap (MulDistribMulAction.toMonoidHom G t) := by
    refine sup_le ?_ ?_
    · intro a ha
      change t • a ∈ I
      apply (show twistCenter τ ≤ I from le_sup_left)
      refine ⟨Subgroup.mem_center_iff.mpr (fun x => ?_), ?_⟩
      · have hc := congrArg (t • ·) (Subgroup.mem_center_iff.mp ha.1 (t⁻¹ • x))
        simpa only [smul_mul', smul_inv_smul] using hc
      · change τ (t • a) = t • a
        rw [hτ, show τ a = a from ha.2]
    · rintro _ ⟨d, rfl⟩
      exact (show j.range ≤ I from le_sup_right) ⟨t • d, he t d⟩
  exact fun a => h a.property

private theorem all_defects (I : Subgroup G) (hI : ∀ (t : Γ) (a : I), t • a.val ∈ I)
    (s : Γ) (x : G) (hx : (s • x)⁻¹ * x ∈ I) (n : ℕ) : ((s ^ n) • x)⁻¹ * x ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := I.mul_mem (hI s ⟨_, ih⟩) hx
    change s • (((s ^ n) • x)⁻¹ * x) * ((s • x)⁻¹ * x) ∈ I at h
    rwa [smul_mul', smul_inv', ← mul_smul, ← pow_succ', mul_assoc, mul_inv_cancel_left] at h

private theorem conj_mem (B : TwistedSpace G X) (ξ : X) (τ : G →* G)
    (had : (B.ad ξ).toMonoidHom = τ) (K : Subgroup G) (x : G) :
    B.conj x ξ ∈ twistedCoset B K ξ ↔ x⁻¹ * τ x ∈ K := by
  have e : B.left (τ x) ξ = B.right ξ x := by
    rw [← had]
    exact (B.chart ξ).apply_symm_apply _
  have hcoord : B.conj x ξ = B.left (x⁻¹ * τ x) ξ := by
    rw [TwistedSpace.conj, B.commute, B.mul_left, e]
  rw [hcoord]
  exact (B.left_bijective ξ).injective.mem_set_image

/-- Solve inside the connected subgroup by pulling a period back
along its point inclusion. -/
private theorem kernel_lang (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d) (s : Γ) (K : Subgroup G)
    (lang : ∀ a ∈ K, PeriodicDefect s a ↔ ∃ b ∈ K, (s • b)⁻¹ * b = a)
    (langD : ∀ d ∈ K.comap j, PeriodicDefect s d ↔ ∃ b ∈ K.comap j, (s • b)⁻¹ * b = d)
    (a : G) (ha : a ∈ K) (hn : a ∈ j.range) (h : ∃ y ∈ K, (s • y)⁻¹ * y = a) :
    ∃ b ∈ K, b ∈ j.range ∧ (s • b)⁻¹ * b = a := by
  obtain ⟨d, rfl⟩ := hn
  obtain ⟨b, hb, eq⟩ := (langD d ha).mp (periodic_of_map j hj he s d ((lang _ ha).mpr h))
  refine ⟨j b, hb, ⟨b, rfl⟩, ?_⟩
  simpa only [map_mul, map_inv, he] using congrArg j eq

/-- Build the two Frobenius actions, keeping the prescribed component homomorphism. -/
private theorem model (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d)
    (τ : G →* G) (hτ : ∀ (t : Γ) (a : G), τ (t • a) = t • τ a)
    (s : Γ) (K : Subgroup G) (hK : ∀ a ∈ K, τ a ∈ K)
    (orbit : ∀ x ∈ K, (∃ n : ℕ, 0 < n ∧ (s ^ n) • x = x) ∧
      ∀ t : Γ, t • x ∈ K ∧ ∃ n : ℕ, t • x = (s ^ n) • x)
    (lang : ∀ a ∈ K, PeriodicDefect s a ↔ ∃ b ∈ K, (s • b)⁻¹ * b = a)
    (langD : ∀ d ∈ K.comap j, PeriodicDefect s d ↔ ∃ b ∈ K.comap j, (s • b)⁻¹ * b = d)
    (support : ∀ x : G, x⁻¹ * τ x ∈ K → ∃ d : D, ∃ k ∈ K, x = j d * k)
    (lifts : ∀ a ∈ twistIsotropy τ j.range, ∃ z ∈ twistCenter τ, z ∈ K ∧
      (∃ r : ℕ, 0 < r ∧ z ^ r = 1) ∧ z⁻¹ * a ∈ j.range)
    (B : TwistedSpace G X) (ξ : X) (had : (B.ad ξ).toMonoidHom = τ)
    (q : twistIsotropy τ j.range →* C) (hq : Function.Surjective q)
    (hk : q.ker.map (twistIsotropy τ j.range).subtype = j.range) :
    ∃ T : IntegralTwistModel Γ B ⊤ (twistIsotropy τ j.range) j.range K ξ
      (twistedCoset B K ξ) C, T.q = q := by
  let I := twistIsotropy τ j.range
  have hI := stable_isotropy j τ he hτ
  have hN (t : Γ) : ∀ x ∈ j.range, t • x ∈ j.range := by
    rintro _ ⟨d, rfl⟩
    exact ⟨t • d, he t d⟩
  obtain ⟨σ, eqσ⟩ := descend q hq hk hI hN s
  let φ : K ≃* K := {
    toFun := fun a => ⟨s • a.val, ((orbit _ a.property).2 s).1⟩
    invFun := fun a => ⟨s⁻¹ • a.val, ((orbit _ a.property).2 s⁻¹).1⟩
    left_inv := fun a => Subtype.ext (inv_smul_smul s a.val)
    right_inv := fun a => Subtype.ext (smul_inv_smul s a.val)
    map_mul' := fun a b => Subtype.ext (smul_mul' s a.val b.val) }
  have compData : IntegralComponentData φ (I.subgroupOf K) (integralComponentMap K q) σ := by
    refine ⟨fun a => hI s ⟨a.val.val, a.property⟩, fun a => eqσ ⟨a.val.val, a.property⟩,
      ?_, ?_⟩
    · intro c
      obtain ⟨a, rfl⟩ := hq c
      obtain ⟨z, hz, hzK, ⟨r, hr, hord⟩, hn⟩ := lifts _ a.property
      obtain ⟨n, hnpos, hfix⟩ := (orbit z hzK).1
      obtain ⟨y, hy, ey⟩ := (lang z hzK).mp (periodic_center s z hz.1 hnpos hfix hr hord)
      have hzI : z ∈ I := (show twistCenter τ ≤ I from le_sup_left) hz
      refine ⟨⟨⟨z, hzK⟩, hzI⟩, ?_, ?_, ⟨⟨y, hy⟩, Subtype.ext ey⟩⟩
      · let b : I := ⟨z, hzI⟩
        have h : q (b⁻¹ * a) = 1 := (mem_kernel q hk _).mpr hn
        rw [map_mul, map_inv, inv_mul_eq_one] at h
        exact h
      · exact Subgroup.mem_center_iff.mpr fun x =>
          Subtype.ext (Subgroup.mem_center_iff.mp hz.1 x.val)
    · rintro a ha ⟨y, ey⟩
      have hn := (mem_kernel q hk ⟨a.val.val, a.property⟩).mp ha
      obtain ⟨b, hb, hbN, eb⟩ := kernel_lang j hj he s K lang langD _ a.val.property hn
        ⟨y.val, y.property, congrArg Subtype.val ey⟩
      have hbI : b ∈ I := (show j.range ≤ I from le_sup_right) hbN
      exact ⟨⟨⟨b, hb⟩, hbI⟩, (mem_kernel q hk ⟨b, hbI⟩).mpr hbN, Subtype.ext eb⟩
  refine ⟨⟨s, φ, σ, q, hk, fun _ => rfl, hI, eqσ, compData, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro k h t
    have hfix : s • k.val = k.val := congrArg Subtype.val h
    obtain ⟨n, en⟩ := ((orbit _ k.property).2 t).2
    rw [en]
    clear en
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ', mul_smul, ih, hfix]
  · intro k h t
    obtain ⟨n, en⟩ := ((orbit _ k.property).2 t).2
    rw [en]
    exact all_defects I hI s k.val h n
  · intro k
    apply (conj_mem B ξ τ had K _).mpr
    exact K.mul_mem (K.inv_mem (K.inv_mem k.property)) (hK _ (K.inv_mem k.property))
  · intro a _ h
    obtain ⟨d, k, hkK, e⟩ := support a⁻¹ ((conj_mem B ξ τ had K _).mp h)
    refine ⟨k⁻¹, K.inv_mem hkK, (j d)⁻¹, j.range.inv_mem ⟨d, rfl⟩, ?_⟩
    rw [← mul_inv_rev, ← e, inv_inv]

end Groups

section Points

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

private theorem equivariant (i : H ⟶ G) (t : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (a : H.affinePoints (CommAlgCat.of F (SeparableClosure F))) :
    H.affinePointsTarget i _ (t • a) = t • H.affinePointsTarget i _ a :=
  (DFunLike.congr_fun (H.affinePointsTarget_naturality i (CommAlgCat.ofHom t.toAlgHom)) a).symm

private theorem injective (i : H ⟶ G) (hi : IsClosedSubgroup i) :
    Function.Injective (H.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F))) := by
  have : Mono i.hom.hom := hi.mono_overHom
  intro x y h
  exact (cancel_mono i.hom.hom).mp h

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem preserves (M : IntegralModel ↥𝒪[F] F G) {f : G ⟶ G} (φ : M.Hom M f) :
    ∀ a ∈ unramifiedUnit M,
      G.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F)) a ∈ unramifiedUnit M := by
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨_, φ.unramifiedIntegralPoints_map_le a ha, ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, baseChangeCoeffEquiv_map]
  exact DFunLike.congr_fun
    (G.affinePointsTarget_naturality f (CommAlgCat.ofHom (inertiaFixedField F).val)) _

end Points

end HyperspecialTwist

open HyperspecialTwist

set_option maxHeartbeats 800000 in
/-- Construct the model from geometric coset factorization, the unramified Lang
criterion, and the existence and integrality of central torsion representatives. -/
private theorem hyperspecialTwistModel_of
    (cosets : GeometricFixedCosetStatement.{u}) (units : UnramifiedUnitLangStatement.{u})
    (lifts : TwistCentralLiftsStatement.{u}) (torsion : UnramifiedCentralTorsionStatement.{u}) :
    HyperspecialTwistModelStatement.{u, v, w} := by
  intro F _ _ _ _ _ G hG M hM
  let : IsAffineHom G.X.hom := hG.isAffineHom
  intro bound α m hm hp hα hext D i hi
  obtain ⟨hcl, hD, _⟩ := (primeToFixed F G hG bound α m hm hp hα).2 D i hi
  obtain ⟨L, e, hL, he, _⟩ := (integralFixed F G hG M hM bound α m hm hp hα hext D i hi).1
  obtain ⟨hinter, hsup⟩ := cosets F G hG M hM α m hm hp hα hext D i hi L e hL he
  obtain ⟨s, hs⟩ := units F
  obtain ⟨_, horbit, hlang⟩ := hs G hG M hM
  have hlangD := (hs D hD L hL).2.2
  rw [hinter] at hlangD
  have hlift := (lifts F G hG α (residueChar F) m (residueChar_prime F) hm hp hα D i hi).2
  intro Γ A N τ I K X B ξ had C _ q hq hk
  refine model _ (injective i hcl) (equivariant i) _ (equivariant α.asIso.hom) s
    (unramifiedUnit M) (preserves M hext.choose) horbit hlang hlangD hsup ?_ B ξ had q hq hk
  intro a ha
  obtain ⟨z, hz, ⟨r, hr, hpr, hzr⟩, hn⟩ := hlift _ ha
  exact ⟨z, hz, torsion F G hG M hM z hz.1 r hr hpr hzr, ⟨r, hr, hzr⟩, hn⟩

/-- A hyperspecial twisted point admits the integral twist model for its
given component map. -/
theorem hyperspecialTwistModel : HyperspecialTwistModelStatement.{u, v, w} :=
  hyperspecialTwistModel_of geometricFixedCoset unramifiedUnitLang twistCentralLifts
    unramifiedCentralTorsion

end Langlands.Endoscopy.Weighted
