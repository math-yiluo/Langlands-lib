import Langlands.Endoscopy.Weighted.UnramifiedTwistAlignment
import Langlands.Endoscopy.Weighted.TransportedTwistProof
import Langlands.Endoscopy.Weighted.IntegralFixedProof
import Langlands.Endoscopy.Weighted.GeometricFixedCosetProof
import Langlands.Endoscopy.Weighted.TwistCentralLiftsProof
import Langlands.Endoscopy.Weighted.UnramifiedCentralTorsionProof
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof

/-! # Proof of the alignment of two integral twisted points -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison LocalGalois.Separable

universe u v

namespace UnramifiedTwistAlignment

section Groups

variable {Γ G D X : Type*} [Group Γ] [Group G] [Group D]
  [MulDistribMulAction Γ G] [MulDistribMulAction Γ D]

/-- Galois conjugates of central elements are central. -/
theorem smul_mem_center (s : Γ) {z : G} (hz : z ∈ Subgroup.center G) :
    s • z ∈ Subgroup.center G := by
  refine Subgroup.mem_center_iff.mpr fun x => ?_
  have hc := congrArg (s • ·) (Subgroup.mem_center_iff.mp hz (s⁻¹ • x))
  simpa only [smul_mul', smul_inv_smul] using hc

/-- The fixed center of an equivariant endomorphism is stable under the action. -/
theorem smul_mem_twistCenter (τ : G →* G) (hτ : ∀ (t : Γ) (a : G), τ (t • a) = t • τ a)
    (t : Γ) {z : G} (hz : z ∈ twistCenter τ) : t • z ∈ twistCenter τ := by
  refine ⟨smul_mem_center t hz.1, ?_⟩
  change τ (t • z) = t • z
  rw [hτ, show τ z = z from hz.2]

/-- For a central `z`, the reversed product of the conjugates of `z * a` is the
product of those of `z` and of `a`, and the first factor is central. -/
theorem iterate_central_mul (s : Γ) {z : G} (hz : z ∈ Subgroup.center G) (a : G) (n : ℕ) :
    (fun x : G => s • x * (z * a))^[n] 1 =
        (fun x : G => s • x * z)^[n] 1 * (fun x : G => s • x * a)^[n] 1 ∧
      (fun x : G => s • x * z)^[n] 1 ∈ Subgroup.center G := by
  induction n with
  | zero => exact ⟨(mul_one 1).symm, Subgroup.one_mem _⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [Function.iterate_succ_apply']
    rw [h1]
    refine ⟨?_, Subgroup.mul_mem _ (smul_mem_center s h2) hz⟩
    have key (P Q : G) : s • (P * Q) * (z * a) = s • P * z * (s • Q * a) := by
      have hc : s • Q * z = z * s • Q := Subgroup.mem_center_iff.mp hz (s • Q)
      calc s • (P * Q) * (z * a) = s • P * (s • Q * z) * a := by
            rw [smul_mul']
            simp only [mul_assoc]
        _ = s • P * (z * s • Q) * a := by rw [hc]
        _ = s • P * z * (s • Q * a) := by simp only [mul_assoc]
    exact key _ _

/-- A period of the reversed products stays a period after multiplication. -/
theorem iterate_mul_eq_one {f : G → G} {n : ℕ} (h : f^[n] 1 = 1) (d : ℕ) :
    f^[n * d] 1 = 1 := by
  rw [Function.iterate_mul]
  exact Function.iterate_fixed h d

/-- A full orbit of a central element has reversed product killed by the
same exponent. Repeating the orbit that many times gives a period. -/
theorem periodic_center (s : Γ) (z : G) (hz : z ∈ Subgroup.center G)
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

/-- Dividing a periodic defect by a central periodic defect leaves a periodic defect. -/
theorem periodic_inv_mul (s : Γ) {z c : G} (hz : z ∈ Subgroup.center G)
    (hzp : PeriodicDefect s z) (hcp : PeriodicDefect s c) : PeriodicDefect s (z⁻¹ * c) := by
  obtain ⟨n₁, hn₁, e₁⟩ := hcp
  obtain ⟨n₂, hn₂, e₂⟩ := hzp
  refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, ?_⟩
  have hsplit := (iterate_central_mul s hz (z⁻¹ * c) (n₁ * n₂)).1
  simp only [mul_inv_cancel_left] at hsplit
  rw [iterate_mul_eq_one e₁, Nat.mul_comm n₁ n₂, iterate_mul_eq_one e₂, one_mul,
    Nat.mul_comm n₂ n₁] at hsplit
  exact hsplit.symm

/-- Pull the vanishing of a reversed product back through an equivariant injection. -/
theorem periodic_of_map (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d) (s : Γ) (d : D)
    (h : PeriodicDefect s (j d)) : PeriodicDefect s d := by
  obtain ⟨n, hn, hprod⟩ := h
  have hs : Function.Semiconj j (fun x : D => s • x * d) (fun x : G => s • x * j d) :=
    fun x => (map_mul j _ _).trans (congrArg (· * j d) (he s x))
  refine ⟨n, hn, hj ?_⟩
  rw [hs.iterate_right n 1, map_one, hprod]

/-- Defects of powers of `s` lie in any stable subgroup containing the defect of `s`. -/
theorem pow_defect_mem (I : Subgroup G) (hI : ∀ (t : Γ), ∀ a ∈ I, t • a ∈ I)
    (s : Γ) (x : G) (hx : (s • x)⁻¹ * x ∈ I) (n : ℕ) : ((s ^ n) • x)⁻¹ * x ∈ I := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := I.mul_mem (hI s _ ih) hx
    rwa [smul_mul', smul_inv', ← mul_smul, ← pow_succ', mul_assoc, mul_inv_cancel_left] at h

/-- In the coordinate of a point with adjoint automorphism `τ`, conjugation by `x`
multiplies on the left by `x⁻¹ τ(x)`. -/
theorem conj_eq_left (B : TwistedSpace G X) (ξ : X) (τ : G →* G)
    (had : (B.ad ξ).toMonoidHom = τ) (x : G) :
    B.conj x ξ = B.left (x⁻¹ * τ x) ξ := by
  have e : B.left (τ x) ξ = B.right ξ x := by
    rw [← had]
    exact (B.chart ξ).apply_symm_apply _
  rw [TwistedSpace.conj, B.commute, B.mul_left, e]

/-- Conjugation by `x` stays in the coset `Kξ` exactly when `x⁻¹ τ(x) ∈ K`. -/
theorem conj_mem (B : TwistedSpace G X) (ξ : X) (τ : G →* G)
    (had : (B.ad ξ).toMonoidHom = τ) (K : Subgroup G) (x : G) :
    B.conj x ξ ∈ twistedCoset B K ξ ↔ x⁻¹ * τ x ∈ K := by
  rw [conj_eq_left B ξ τ had]
  exact (B.left_bijective ξ).injective.mem_set_image

/-- The group-theoretic alignment. From the coset factorization, the Lang
criterion on `K` and on its neutral part, and the central torsion lifts, the
transporter `y` is adjusted on the right inside `j.range` so that it lies in `K`
and all its defects are central and fixed. -/
theorem align (j : D →* G) (hj : Function.Injective j)
    (he : ∀ (t : Γ) (d : D), j (t • d) = t • j d)
    (τ : G →* G) (hτ : ∀ (t : Γ) (a : G), τ (t • a) = t • τ a)
    (s : Γ) (K : Subgroup G)
    (orbit : ∀ x ∈ K, (∃ n : ℕ, 0 < n ∧ (s ^ n) • x = x) ∧
      ∀ t : Γ, t • x ∈ K ∧ ∃ n : ℕ, t • x = (s ^ n) • x)
    (lang : ∀ a ∈ K, PeriodicDefect s a ↔ ∃ b ∈ K, (s • b)⁻¹ * b = a)
    (langD : ∀ d ∈ K.comap j, PeriodicDefect s d ↔ ∃ b ∈ K.comap j, (s • b)⁻¹ * b = d)
    (support : ∀ x : G, x⁻¹ * τ x ∈ K → ∃ d : D, ∃ k ∈ K, x = j d * k)
    (lifts : ∀ a ∈ twistIsotropy τ j.range, ∃ z ∈ twistCenter τ, z ∈ K ∧
      (∃ r : ℕ, 0 < r ∧ z ^ r = 1) ∧ z⁻¹ * a ∈ j.range)
    (y : G) (hy : ∀ t : Γ, (t • y)⁻¹ * y ∈ twistIsotropy τ j.range)
    (hyK : y⁻¹⁻¹ * τ y⁻¹ ∈ K) :
    ∃ d ∈ j.range, y * d ∈ K ∧ ∀ t : Γ, (t • (y * d))⁻¹ * (y * d) ∈ twistCenter τ := by
  let I := twistIsotropy τ j.range
  have hNI : j.range ≤ I := le_sup_right
  -- Factor `y = t n` with `t ∈ K` and `n` neutral.
  obtain ⟨d₀, k₀, hk₀, e₀⟩ := support y⁻¹ hyK
  have ht : y * j d₀ = k₀⁻¹ := by
    rw [← inv_inv y, e₀, mul_inv_rev, inv_mul_cancel_right]
  have htK : k₀⁻¹ ∈ K := K.inv_mem hk₀
  -- The Frobenius defect of `t` lies in `K` and in `I`.
  have hcK : (s • k₀⁻¹)⁻¹ * k₀⁻¹ ∈ K := K.mul_mem (K.inv_mem ((orbit _ htK).2 s).1) htK
  have hcI : (s • k₀⁻¹)⁻¹ * k₀⁻¹ ∈ I := by
    rw [← ht, smul_mul', ← he]
    have e : (s • y * j (s • d₀))⁻¹ * (y * j d₀) = (j (s • d₀))⁻¹ * ((s • y)⁻¹ * y) * j d₀ := by
      group
    rw [e]
    exact I.mul_mem (I.mul_mem (I.inv_mem (hNI ⟨_, rfl⟩)) (hy s)) (hNI ⟨_, rfl⟩)
  -- Split off a central torsion lift.
  obtain ⟨z, hz, hzK, ⟨r, hr, hzr⟩, hza⟩ := lifts _ hcI
  have haK : z⁻¹ * ((s • k₀⁻¹)⁻¹ * k₀⁻¹) ∈ K := K.mul_mem (K.inv_mem hzK) hcK
  have hcp : PeriodicDefect s ((s • k₀⁻¹)⁻¹ * k₀⁻¹) := (lang _ hcK).mpr ⟨k₀⁻¹, htK, rfl⟩
  obtain ⟨n, hn, hfix⟩ := (orbit z hzK).1
  have hzp := periodic_center s z hz.1 hn hfix hr hzr
  have hap := periodic_inv_mul s hz.1 hzp hcp
  -- Solve the Lang equation for the neutral part inside `j.range`.
  obtain ⟨a', ha'⟩ := hza
  have ha'K : a' ∈ K.comap j := by
    change j a' ∈ K
    rw [ha']
    exact haK
  obtain ⟨b', hb'K, eb'⟩ := (langD a' ha'K).mp (periodic_of_map j hj he s a' (ha' ▸ hap))
  have hbK : j b' ∈ K := hb'K
  have eb : (s • j b')⁻¹ * j b' = z⁻¹ * ((s • k₀⁻¹)⁻¹ * k₀⁻¹) := by
    rw [← ha', ← eb', map_mul, map_inv, he]
  have hc : (s • k₀⁻¹)⁻¹ * k₀⁻¹ = z * ((s • j b')⁻¹ * j b') := by
    rw [eb, mul_inv_cancel_left]
  -- The adjusted transporter.
  have hk : y * (j d₀ * (j b')⁻¹) = k₀⁻¹ * (j b')⁻¹ := by rw [← mul_assoc, ht]
  have hkK : k₀⁻¹ * (j b')⁻¹ ∈ K := K.mul_mem htK (K.inv_mem hbK)
  have hdef : (s • (k₀⁻¹ * (j b')⁻¹))⁻¹ * (k₀⁻¹ * (j b')⁻¹) = z := by
    have hzc := Subgroup.mem_center_iff.mp hz.1 (s • j b')
    calc (s • (k₀⁻¹ * (j b')⁻¹))⁻¹ * (k₀⁻¹ * (j b')⁻¹)
        = (s • j b') * ((s • k₀⁻¹)⁻¹ * k₀⁻¹) * (j b')⁻¹ := by
          rw [smul_mul', smul_inv' s (j b')]
          group
      _ = (s • j b') * z * (s • j b')⁻¹ := by
          rw [hc]
          group
      _ = z := by
          rw [hzc]
          group
  refine ⟨j d₀ * (j b')⁻¹, j.range.mul_mem ⟨d₀, rfl⟩ (j.range.inv_mem ⟨b', rfl⟩), ?_, ?_⟩
  · rw [hk]
    exact hkK
  · intro t
    rw [hk]
    obtain ⟨m, em⟩ := ((orbit _ hkK).2 t).2
    rw [em]
    exact pow_defect_mem (twistCenter τ) (fun t _ ha => smul_mem_twistCenter τ hτ t ha) s _
      (by rw [hdef]; exact hz) m

end Groups

section Points

variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}

/-- Group-scheme homomorphisms commute with the Galois action on geometric points. -/
theorem equivariant (i : H ⟶ G) (t : SeparableClosure F ≃ₐ[F] SeparableClosure F)
    (a : H.affinePoints (CommAlgCat.of F (SeparableClosure F))) :
    H.affinePointsTarget i _ (t • a) = t • H.affinePointsTarget i _ a :=
  (DFunLike.congr_fun (H.affinePointsTarget_naturality i (CommAlgCat.ofHom t.toAlgHom)) a).symm

/-- A closed subgroup is injective on geometric points. -/
theorem injective (i : H ⟶ G) (hi : IsClosedSubgroup i) :
    Function.Injective (H.affinePointsTarget i (CommAlgCat.of F (SeparableClosure F))) := by
  have : Mono i.hom.hom := hi.mono_overHom
  intro x y h
  exact (cancel_mono i.hom.hom).mp h

end Points

/-- Conjugation by the inverse of the identity is trivial. -/
theorem conj_inv_one {G X : Type*} [Group G] (B : TwistedSpace G X) (p : X) :
    B.conj 1⁻¹ p = p := by
  rw [inv_one, TwistedSpace.conj, inv_one, B.one_left, B.right_one]

end UnramifiedTwistAlignment

open UnramifiedTwistAlignment

-- The Galois action on points elaborated here and the one inside `twistLocus`
-- in the statement carry definitionally equal but differently presented monoid
-- structures; unifying them needs a higher heartbeat limit.
set_option maxHeartbeats 800000 in
/-- Two integral twisted points are aligned by a right neutral adjustment
whose Galois defects are central and fixed. -/
theorem unramifiedTwistAlignment : UnramifiedTwistAlignmentStatement.{u, v} := by
  intro F _ _ _ _ _ G hG M hM
  let : IsAffineHom G.X.hom := hG.isAffineHom
  intro bound Γ A X B T hη y hy hξ
  -- Transport at the identity: an automorphism `δ` inducing the action of the
  -- base point, extending to the model, with a neutral fixed group.
  have h1 : (1 : G.affinePoints A) ∈ twistLocus Γ ⊤ T.I :=
    ⟨Subgroup.mem_top _, fun g => by rw [smul_one, inv_one, one_mul]; exact T.I.one_mem⟩
  obtain ⟨-, δ, hδm, hδ, hext, ⟨H, j, hj⟩, hall⟩ :=
    transportedTwist F G hG M hM bound T 1 h1
  rw [conj_inv_one] at hδ hext
  obtain ⟨hjc, hH, hN, -⟩ := hall H j hj
  have hN' : (H.affinePointsTarget j A).range = T.N := by
    rw [hN]
    ext x
    simp
  have hext' := hext hη
  obtain ⟨L, e, hL, he, -⟩ :=
    (integralFixed F G hG M hM bound δ T.m T.pos T.tame hδm hext' H j hj).1
  obtain ⟨hinter, hsup⟩ :=
    geometricFixedCoset F G hG M hM δ T.m T.pos T.tame hδm hext' H j hj L e hL he
  obtain ⟨s, hs⟩ := unramifiedUnitLang F
  obtain ⟨hint, horbit, hlang⟩ := hs G hG M hM
  have hlangD := (hs H hH L hL).2.2
  rw [hinter] at hlangD
  have hlift :=
    (twistCentralLifts F G hG δ (residueChar F) T.m (residueChar_prime F) T.pos T.tame hδm
      H j hj).2
  let τ := G.affinePointsTarget δ.asIso.hom A
  have hτ : (B.ad T.base).toMonoidHom = τ := hδ
  have hI : T.I = twistIsotropy τ (H.affinePointsTarget j A).range := by
    rw [hN']
    exact congrArg (twistIsotropy · T.N) hτ
  -- Elements of the neutral group fix the base point.
  have hfixN (d : H.affinePoints A) :
      τ (H.affinePointsTarget j A d) = H.affinePointsTarget j A d := by
    change (d ≫ j.hom.hom) ≫ δ.asIso.hom.hom.hom = d ≫ j.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hj.comp_eq]
  -- Integrality of both points gives the coset condition for `y⁻¹`.
  have hmapK : M.integralPoints.map (twistRationalMap F G) ≤ unramifiedUnit M := by
    rintro _ ⟨x, hx, rfl⟩
    rw [hint] at hx
    exact hx
  have hyK : y⁻¹⁻¹ * τ y⁻¹ ∈ unramifiedUnit M := by
    refine (conj_mem B T.base τ hτ (unramifiedUnit M) y⁻¹).mp ?_
    obtain ⟨g₀, hg₀, e₀⟩ := hη
    obtain ⟨g₁, hg₁, e₁⟩ := hξ
    have e₀ : B.left g₀ T.origin = T.base := e₀
    have e₁ : B.left g₁ T.origin = B.conj y⁻¹ T.base := e₁
    refine ⟨g₁ * g₀⁻¹, (unramifiedUnit M).mul_mem (hmapK hg₁)
      ((unramifiedUnit M).inv_mem (hmapK hg₀)), ?_⟩
    calc B.left (g₁ * g₀⁻¹) T.base = B.left (g₁ * g₀⁻¹) (B.left g₀ T.origin) := by rw [e₀]
      _ = B.left g₁ T.origin := by rw [← B.mul_left, inv_mul_cancel_right]
      _ = B.conj y⁻¹ T.base := e₁
  have hyI : ∀ t : Γ, (t • y)⁻¹ * y ∈ twistIsotropy τ (H.affinePointsTarget j A).range := by
    intro t
    have h : (t • y)⁻¹ * y ∈ T.I := hy.2 t
    rw [hI] at h
    exact h
  obtain ⟨d, hd, hdK, hdef⟩ := align (H.affinePointsTarget j A) (injective j hjc)
    (equivariant j) τ (equivariant δ.asIso.hom) s (unramifiedUnit M) horbit hlang hlangD hsup
    (fun a ha => by
      obtain ⟨z, hz, ⟨r, hr, hpr, hzr⟩, hn⟩ := hlift a ha
      exact ⟨z, hz, unramifiedCentralTorsion F G hG M hM z hz.1 r hr hpr hzr, ⟨r, hr, hzr⟩, hn⟩)
    y hyI hyK
  refine ⟨d, hN' ▸ hd, hdK, ?_, ?_⟩
  · obtain ⟨d', rfl⟩ := hd
    rw [mul_inv_rev, TwistedSpace.conj_mul]
    congr 1
    rw [conj_eq_left B T.base τ hτ, inv_inv, map_inv τ, hfixN, mul_inv_cancel, B.one_left]
  · intro σ
    rw [hτ]
    exact hdef σ

end Langlands.Endoscopy.Weighted
